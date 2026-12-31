module

public import OutletDesignFollowup1.Target
public import OutletDesign.Proof
import Mathlib.Tactic

@[expose] public section

namespace OutletDesignFollowup1
open OutletDesign Finset

variable {n : ℕ} [NeZero n] {s : Finset (ZMod n)} {t : Vec (ZMod n)}
  {d : ℕ} {K ε : ℚ}

lemma npos (n : ℕ) [NeZero n] : 0 < (n : ℚ) := by exact_mod_cast NeZero.pos n

lemma unit_mass (n : ℕ) [NeZero n] : Mass (uniform n) 1 := by
  have h := npos n
  exact ⟨fun _ => by unfold uniform; positivity,by
    simp [uniform,ZMod.card,h.ne']⟩

lemma net (n : ℕ) [NeZero n] : Network (cycle n) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold cycle
    split_ifs <;> norm_num
  · intro i j
    unfold cycle
    exact add_comm _ _
  intro B hB hne
  by_contra! h
  obtain ⟨a,ha⟩ := hB
  have step (i : ZMod n) (hi : i ∈ B) : i+1 ∈ B := by
    by_contra hu
    have h' := h i hi (i+1) hu
    unfold cycle at h'
    rw [ite_eq_left rfl] at h'
    split at h' <;> norm_num at h'
  have walk (m : ℕ) : a+(m : ZMod n) ∈ B := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact step _ ih
  apply hne
  apply eq_univ_of_forall
  intro j
  simpa using walk (j-a).val

lemma cycle_lap (u : Vec (ZMod n)) (i : ZMod n) :
    lap (cycle n) u i = 2*u i - u (i+1) - u (i-1) := by
  have h₁ (j : ZMod n) : i = j+1 ↔ j = i-1 := by rw [eq_sub_iff_add_eq,eq_comm]
  simp only [lap,cycle,h₁,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- The curvature is fixed on a run of unobserved sites. -/
lemma forward (ht : Grounded (cycle n) s (uniform n) t)
    (a : ZMod n) (k : ℕ)
    (h : ∀ j : ℕ, 0 < j → j < k → a + (j : ZMod n) ∉ s) :
    t (a+k) = t a + (k:ℚ)*(t (a+1)-t a) - (k:ℚ)*(k-1)/(2*n) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih ih' =>
    have hl := ht.2 _ (h (k+1) (by omega) (by omega))
    rw [cycle_lap,uniform,Nat.cast_succ,← add_assoc,add_sub_cancel_right] at hl
    have h₁ := ih (fun j hj hj' => h j hj (by omega))
    have h₂ := ih' (fun j hj hj' => h j hj (by omega))
    rw [Nat.cast_succ,← add_assoc] at h₂
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,← add_assoc]
    rw [h₁,h₂] at hl
    have hn := (npos n).ne'
    push_cast at hl ⊢
    field_simp [hn] at hl ⊢
    linarith

lemma interpolate (ht : Grounded (cycle n) s (uniform n) t)
    (a : ZMod n) (l k : ℕ) (hk : k ≤ l)
    (h : ∀ j : ℕ, 0 < j → j < l → a + (j : ZMod n) ∉ s) :
    (l:ℚ) * t (a+k) = ((l:ℚ)-k)*t a + (k:ℚ) * t (a+l) +
      (l:ℚ)*((k:ℚ)*(l-k)/(2*n)) := by
  rw [forward ht a l h,forward ht a k (fun j hj hj' => h j hj (hj'.trans_le hk))]
  ring

def halfprod (d : ℕ) : ℕ := (d/2)*(d-d/2)

lemma product_max {l k : ℕ} (hk : k ≤ l) (hl : l ≤ d) :
    (k:ℚ)*((l:ℚ)-k) ≤ ↑(halfprod d) := by
  have h₀ : k ≤ d := hk.trans hl
  have h₁ : (k:ℚ)*((l:ℚ)-k) ≤ (k:ℚ)*((d:ℚ)-k) := by
    gcongr
  refine h₁.trans ?_
  unfold halfprod
  rw [Nat.cast_mul,Nat.cast_sub (by omega)]
  rcases le_or_gt k (d/2) with ho|ho
  · have hh : (k:ℚ) ≤ ↑(d/2) := by exact_mod_cast ho
    have hb : (k:ℚ) + ↑(d/2) ≤ (d:ℚ) := by exact_mod_cast (show k+d/2 ≤ d by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hb)]
  · have hh : (↑(d/2):ℚ) ≤ k := by exact_mod_cast ho.le
    have hb : (d:ℚ) ≤ (k:ℚ) + ↑(d/2) := by exact_mod_cast (show d ≤ k+d/2 by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hb)]

lemma halfprod_strict (hd : 1 ≤ d) : (halfprod d:ℚ) < ↑(halfprod (d+1)) := by
  have h : halfprod (d+1) = halfprod d + (d+1)/2 := by
    unfold halfprod
    rcases Nat.even_or_odd d with ⟨k,hk⟩|⟨k,hk⟩
    · rw [show (d+1)/2=k by omega,show d/2=k by omega,
        show d+1-k=k+1 by omega,show d-k=k by omega]
      ring
    · rw [show (d+1)/2=k+1 by omega,show d/2=k by omega,
        show d+1-(k+1)=k+1 by omega,show d-k=k+1 by omega]
      ring
  exact_mod_cast (show halfprod d < halfprod (d+1) by omega)

omit [NeZero n] in
lemma bracket (hc : Covers s d) (i : ZMod n) :
    ∃ (a : ZMod n) (l k : ℕ), 0 < l ∧ l ≤ d ∧ k < l ∧ i = a+k ∧ a ∈ s ∧ a+l ∈ s ∧
      ∀ j : ℕ, 0 < j → j < l → a + (j : ZMod n) ∉ s := by
  classical
  let k := Nat.find (hc i)
  have hk : k < d ∧ i-(k:ZMod n) ∈ s := Nat.find_spec (hc i)
  let a := i-(k:ZMod n)
  have hi : i = a+k := (sub_add_cancel _ _).symm
  have ex : ∃ l : ℕ, 0 < l ∧ l ≤ d ∧ a+(l:ZMod n) ∈ s := by
    obtain ⟨u,hu,hu'⟩ := hc (a+d)
    refine ⟨d-u,by omega,by omega,?_⟩
    rw [Nat.cast_sub hu.le,← add_sub_assoc]
    exact hu'
  let l := Nat.find ex
  have hl : 0 < l ∧ l ≤ d ∧ a+(l:ZMod n) ∈ s := Nat.find_spec ex
  have hkl : k < l := by
    by_contra! hh
    have hm : i-((k-l:ℕ):ZMod n) ∈ s := by
      rw [Nat.cast_sub hh,← sub_add]
      exact hl.2.2
    have hm' : k ≤ k-l := Nat.find_min' (hc i) ⟨by omega,hm⟩
    omega
  refine ⟨a,l,k,hl.1,hl.2.1,hkl,hi,hk.2,hl.2.2,?_⟩
  intro j hj hj' hj''
  exact (Nat.find_min ex hj') ⟨hj,hj'.le.trans hl.2.1,hj''⟩

def height (n d : ℕ) : ℚ := (halfprod d:ℚ)/(2*n)

lemma upper (ht : Grounded (cycle n) s (uniform n) t)
    (hc : Covers s d) (i : ZMod n) : t i ≤ height n d := by
  obtain ⟨a,l,k,hl,hld,hk,rfl,ha,hb,hm⟩ := bracket hc i
  have h := interpolate ht a l k hk.le hm
  rw [ht.1 _ ha,ht.1 _ hb,mul_zero,mul_zero,add_zero,zero_add] at h
  rw [mul_left_cancel₀ (show (l:ℚ) ≠ 0 by positivity) h]
  exact div_le_div_of_nonneg_right (product_max hk.le hld) (by have := npos n; positivity)

lemma lower (ht : Grounded (cycle n) s (uniform n) t) (hn : ∀ i, 0 ≤ t i)
    {p : ZMod n} (hp : ∀ i, t i ≤ t p) (hd : 1 ≤ d)
    (hc : ¬ Covers s (d-1)) : height n d ≤ t p := by
  unfold Covers at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  let a := i - ((d-1:ℕ) : ZMod n)
  have hm (j : ℕ) (hj : 0 < j) (hj' : j < d) : a+(j:ZMod n) ∉ s := by
    have h := hi (d-1-j) (by omega)
    rw [Nat.cast_sub (by omega),← sub_add] at h
    exact h
  have h := interpolate ht a d (d/2) (by omega) hm
  have h₀ : (0:ℚ) ≤ (d:ℚ) - ↑(d/2) :=
    sub_nonneg.mpr (by exact_mod_cast (show d/2 ≤ d by omega))
  have hpos : 0 < (d:ℚ) := by exact_mod_cast (show 0 < d by omega)
  refine le_trans ?_ (hp (a+↑(d/2)))
  rw [height,halfprod,Nat.cast_mul,Nat.cast_sub (by omega)]
  apply le_of_mul_le_mul_left _ hpos
  rw [h]
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀ (hn a))
    (mul_nonneg (Nat.cast_nonneg _) (hn _)))

omit [NeZero n] in
lemma cost_eq : cost n d K ε = ε + K * height n d / 2 := by
  unfold cost height halfprod
  ring

lemma mask (hs : s.Nonempty) (hd : 1 ≤ d) (hK : 0 < K) (he : 0 ≤ ε) :
    (Achieves s K ε (cost n d K ε) ↔ Covers s d) ∧
    (Covers s d → ¬ Covers s (d-1) →
      ∀ R, Achieves s K ε R ↔ cost n d K ε ≤ R) := by
  obtain ⟨t,ht,_⟩ := grounded_exists (net n) hs (uniform n)
  have hn := grounded_nonneg (net n) hs (unit_mass n) ht
  obtain ⟨p,_,hp⟩ := exists_max_image (univ : Finset (ZMod n)) t univ_nonempty
  have hm (i : ZMod n) := hp i (mem_univ i)
  have h (R : ℚ) : Achieves s K ε R ↔ ε+K*t p/2 ≤ R :=
    characterize (net n) hs (unit_mass n) (unit_mass n) hK.le he ht hm R
  constructor
  · rw [h,cost_eq]
    constructor
    · intro hu
      by_contra hc
      have hl := lower ht hn hm (show 1 ≤ d+1 by omega) (by simpa using hc)
      have hlt : height n d < height n (d+1) :=
        div_lt_div_of_pos_right (halfprod_strict hd) (by have := npos n; positivity)
      linarith [mul_lt_mul_of_pos_left (hlt.trans_le hl) hK]
    · intro hc
      linarith [mul_le_mul_of_nonneg_left (upper ht hc p) hK.le]
  · intro hc hc' R
    have hr := le_antisymm (upper ht hc p) (lower ht hn hm hd hc')
    rw [h,hr,cost_eq]

lemma count_lower (hc : Covers s d) : n ≤ s.card*d := by
  let B := (s ×ˢ range d).image (fun q => q.1 + (q.2 : ZMod n))
  have he : B = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨j,hj,hm⟩ := hc i
    exact mem_image.mpr ⟨(i-j,j),mem_product.mpr ⟨hm,mem_range.mpr hj⟩,sub_add_cancel i _⟩
  calc
    n = B.card := by rw [he,card_univ,ZMod.card]
    _ ≤ (s ×ˢ range d).card := card_image_le
    _ = _ := by rw [card_product,card_range]

lemma count_upper {m : ℕ} (hd : 1 ≤ d) (h : n ≤ m*d) :
    ∃ s : Finset (ZMod n), s.Nonempty ∧ s.card ≤ m ∧ Covers s d := by
  let S := (range m).image fun j => (↑(j*d):ZMod n)
  have hm : 0 < m := by
    by_contra! he
    rw [show m=0 by omega,zero_mul] at h
    exact (NeZero.pos n).not_ge h
  refine ⟨S,⟨_,mem_image_of_mem _ (mem_range.mpr hm)⟩,
    card_image_le.trans (card_range m).le,?_⟩
  intro i
  have h₁ := Nat.mod_lt i.val (show 0 < d from hd)
  have h₂ : i.val/d < m :=
    (Nat.div_lt_iff_lt_mul (show 0 < d from hd)).mpr ((ZMod.val_lt i).trans_le h)
  refine ⟨i.val % d,h₁,mem_image.mpr ⟨i.val/d,mem_range.mpr h₂,?_⟩⟩
  rw [eq_sub_iff_add_eq,← Nat.cast_add,Nat.div_add_mod' i.val d,ZMod.natCast_zmod_val]

theorem solution : OutletDesignFollowup1Target := by
  intro n d _ _ hd K ε hK he
  refine ⟨net n,unit_mass n,fun s hs => mask hs hd hK he,?_⟩
  intro m
  constructor
  · rintro ⟨s,hs,hcard,h⟩
    exact (count_lower ((mask hs hd hK he).1.mp h)).trans (Nat.mul_le_mul_right d hcard)
  · intro h
    obtain ⟨s,hs,hcard,hc⟩ := count_upper hd h
    exact ⟨s,hs,hcard,(mask hs hd hK he).1.mpr hc⟩

end OutletDesignFollowup1
