module

public import ScanSaturation.Target
public import CriticalScan.Proof
import Mathlib.Tactic

@[expose] public section

namespace ScanSaturation
open Finset OutletScan CriticalScan

variable {n K m : ℕ} [NeZero n] {z v w r : Vec n} {x y b : Load n} {ε : ℚ}
  {i j a p : ZMod n}

set_option maxHeartbeats 1000000

/-! ## What equality in the quadratic bound forces -/

lemma saturated_iff (hn : 3 ≤ n) (he : ε < 1/2) (K : ℕ) (z : Vec n) :
    (candidates K z ε).card = n^2 ↔ ∀ a p : ZMod n,
      ∃ x ∈ candidates K z ε, label x = a ∧ pick z x = p := by
  let T := (candidates K z ε).image (strictKey (pick z))
  have hT : T.card = (candidates K z ε).card :=
    card_image_of_injOn (strict_key_inj hn he K z)
  have hu : Fintype.card (ZMod n × ZMod n) = n^2 := by
    simp [Fintype.card_prod,ZMod.card,pow_two]
  constructor
  · intro h a p
    have u : T = univ := eq_univ_of_card T (hT.trans (h.trans hu.symm))
    have hmem : (a,p) ∈ T := by rw [u]; exact mem_univ _
    obtain ⟨x,hx,hkey⟩ := mem_image.mp hmem
    exact ⟨x,hx,Prod.mk.inj hkey⟩
  · intro h
    have u : T = univ := by
      apply eq_univ_iff_forall.mpr
      rintro ⟨a,p⟩
      obtain ⟨x,hx,e,f⟩ := h a p
      exact mem_image.mpr ⟨x,hx,Prod.ext e f⟩
    rw [← hT,u,card_univ,hu]

lemma at_peak (hn : 3 ≤ n) (he : ε < 1/2)
    (hs : (candidates K z ε).card = n^2) (b : Load n) (a p : ZMod n) :
    ∃ x ∈ candidates K z ε, label x - label b = a ∧
      ∀ i, i ≠ p → res z x i < res z x p := by
  have hr := (saturated_iff hn he K z).mp hs
  obtain ⟨x,hx,hℓ,hp⟩ := hr (a+label b) p
  refine ⟨x,hx,by rw [hℓ,add_sub_cancel_right],fun i hi => ?_⟩
  have hp' : p ∈ crest z x := hp ▸ pick_mem z x
  apply crest_lt hp'
  intro h
  obtain ⟨y,hy,hℓ',hp''⟩ := hr (a+label b) i
  have hxy := strict_inj hn he hx hy (hℓ.trans hℓ'.symm) h (hp'' ▸ pick_mem z y)
  exact hi (hp''.symm.trans (hxy ▸ hp))

lemma phase_diff (hn : 3 ≤ n) (hm : units x = units b)
    (hl : label x - label b = a) (z : Vec n) (i j : ZMod n) :
    ∃ t : ℤ, (res z x i-res z x j) - (phase b z a i-phase b z a j) = t := by
  obtain ⟨q,hq,eq⟩ := diff hn hm z i j
  apply div_int (n:=n) (r:=q - ((i.val:ℤ)-j.val)*a.val)
  · unfold phase
    unfold res at hq ⊢
    push_cast
    field_simp [size_ne n]
    linarith
  · push_cast
    simp only [eq,hl,ZMod.natCast_zmod_val,sub_self]

lemma forced_sep (hn : 3 ≤ n) (he : ε < 1/2) (hb : units b = K)
    (hs : (candidates K z ε).card = n^2) : Separated b z ε := by
  intro a i j hij t
  obtain ⟨x,hx,hℓ,hp⟩ := at_peak hn he hs b a i
  obtain ⟨y,hy,hℓ',hq⟩ := at_peak hn he hs b a j
  obtain ⟨u,hu⟩ := phase_diff hn ((mass hx).trans hb.symm) hℓ z i j
  obtain ⟨s,hs'⟩ := phase_diff hn ((mass hy).trans hb.symm) hℓ' z i j
  by_contra! h
  obtain ⟨l,r⟩ := abs_lt.mp h
  have h₁ : u+t ≤ 0 := by
    have ht : (u:ℚ)+t < 1 := by linarith only [hu,bound hx i j,l]
    have ht' : u+t < 1 := by exact_mod_cast ht
    omega
  have h₂ : 0 ≤ s+t := by
    have ht : (-1:ℚ) < (s:ℚ)+t := by linarith only [hs',bound hy j i,r]
    have ht' : -1 < s+t := by exact_mod_cast ht
    omega
  have hut : (u:ℚ) ≤ s := by exact_mod_cast (show u ≤ s by omega)
  linarith only [hut,hu,hs',hp j hij.symm,hq i hij]

/-! ## The floor correction is local and exact -/

def cost (b : Load n) (r : Vec n) (i : ZMod n) : ℤ :=
  (n:ℤ) * b i + edgeFloor r i - edgeFloor r (i-1)

omit [NeZero n] in
lemma floor_change (hc : Change v a) (hw : ∀ i, w i = r i + v i) (i : ZMod n) :
    (edgeFloor w i:ℚ) - edgeFloor r i = (n:ℚ)*(v i - v (i+1)) ∧
    (edgeFloor w i : ZMod n) = (edgeFloor r i : ZMod n) - a := by
  obtain ⟨q,hq,eq⟩ := hc i (i+1)
  have h : edgeFloor w i = edgeFloor r i + q := by
    unfold edgeFloor
    rw [hw,hw,show (n:ℚ) * (r i + v i - (r (i+1) + v (i+1))) =
      (n:ℚ)*(r i - r (i+1)) + q by linarith only [hq],Int.floor_add_intCast]
  rw [h,Int.cast_add,Int.cast_add,eq,hq]
  constructor <;> ring

omit [NeZero n] in
lemma cost_identity (b : Load n) (hc : Change v a)
    (hw : ∀ i, w i = r i + v i) (i : ZMod n) :
    (cost b r i:ℚ) = (n:ℚ)*((b i:ℚ) - lap v i) +
                      edgeFloor w i - edgeFloor w (i-1) := by
  have h := (floor_change hc hw i).1
  have g := (floor_change hc hw (i-1)).1
  rw [sub_add_cancel] at g
  unfold cost lap
  push_cast
  linarith only [h,g]

lemma cost_invariant (hn : 3 ≤ n) (hm : units x = units b)
    (z : Vec n) (i : ZMod n) :
    cost b (res z b) i = cost x (res z x) i := by
  have h : ∀ j, res z x j = res z b j + (scan x j - scan b j) :=
    fun j => by unfold res; ring
  have e := cost_identity b (scan_change hn hm) h i
  have q : lap (fun j => scan x j - scan b j) i = (b i:ℚ) - x i := by
    have f := scan_lap hn x i
    have g := scan_lap hn b i
    rw [hm] at f
    unfold lap at *
    linarith only [f,g]
  rw [q,sub_sub_cancel] at e
  unfold cost at e ⊢
  exact_mod_cast e

omit [NeZero n] in
lemma next_ne (hn : 3 ≤ n) (i : ZMod n) : i+1 ≠ i := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero i).symm))

omit [NeZero n] in
lemma prev_ne (hn : 3 ≤ n) (i : ZMod n) : i-1 ≠ i := by
  intro h
  have h' := sub_add_cancel i (1:ZMod n)
  rw [h] at h'
  exact next_ne hn i h'

lemma forced_cost (hn : 3 ≤ n) (he : ε < 1/2) (hb : units b = K)
    (hs : (candidates K z ε).card = n^2) : Affordable b z := by
  change ∀ i, (n:ℤ) ≤ cost b (res z b) i
  intro i
  obtain ⟨x,hx,hℓ,hp⟩ :=
    at_peak hn he hs b (edgeFloor (res z b) (i-1)) i
  have hm := (mass hx).trans hb.symm
  rw [cost_invariant hn hm]
  have hneg : edgeFloor (res z x) (i-1) < 0 := by
    apply Int.floor_lt.mpr
    rw [sub_add_cancel,Int.cast_zero]
    exact mul_neg_of_pos_of_neg (size_pos n) (sub_neg.mpr (hp _ (prev_ne hn i)))
  have hpos : 0 ≤ edgeFloor (res z x) i := by
    apply Int.le_floor.mpr
    rw [Int.cast_zero]
    exact mul_nonneg (size_pos n).le (sub_nonneg.mpr (hp _ (next_ne hn i)).le)
  have h : ∀ j, res z x j = res z b j + (scan x j - scan b j) :=
    fun j => by unfold res; ring
  have eq := (floor_change (scan_change hn hm) h (i-1)).2
  rw [hℓ,sub_self] at eq
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
  have hl := Int.le_of_dvd (neg_pos.mpr hneg) (dvd_neg.mpr hd)
  have h₀ : (0:ℤ) ≤ n*x i := by positivity
  unfold cost
  omega

lemma cost_suffices (he : ε < 1/2) (ha : Affordable b z) (hc : Change v a)
    (hw : ∀ i, w i = res z b i + v i)
    (hs : ∀ i j, w i - w j ≤ 2*ε) (i : ZMod n) : lap v i ≤ b i := by
  have hcut : (n:ℚ) ≤ cost b (res z b) i := by
    exact_mod_cast (show (n:ℤ) ≤ cost b (res z b) i from ha i)
  rw [cost_identity b hc hw] at hcut
  have upper : edgeFloor w i < (n:ℤ) := by
    apply Int.floor_lt.mpr
    rw [Int.cast_natCast]
    simpa using mul_lt_mul_of_pos_left (show w i-w (i+1) < 1 by
      linarith only [hs i (i+1),he]) (size_pos n)
  have lower : -(n:ℤ) ≤ edgeFloor w (i-1) := by
    apply Int.le_floor.mpr
    rw [sub_add_cancel,Int.cast_neg,Int.cast_natCast]
    simpa using mul_le_mul_of_nonneg_left (show -1 ≤ w (i-1)-w i by
      linarith only [hs i (i-1),he]) (size_pos n).le
  have up : (edgeFloor w i:ℚ) < n := by exact_mod_cast upper
  have lo : -(n:ℚ) ≤ edgeFloor w (i-1) := by exact_mod_cast lower
  obtain ⟨t,ht⟩ := hc.integral i
  by_contra! ht'
  have ht₁ : (b i:ℤ) < t := by exact_mod_cast (ht'.trans_eq ht)
  have ht₂ : (b i:ℚ)+1 ≤ t := by exact_mod_cast (show (b i:ℤ)+1 ≤ t by omega)
  rw [ht] at hcut
  linarith only [up,lo,hcut,mul_le_mul_of_nonneg_left ht₂ (size_pos n).le]

/-! ## A lift for every prescribed label and maximum -/

def tilt (b : Load n) (z : Vec n) (a p i : ZMod n) : ℚ :=
  (i.val:ℚ) * a.val / n + (⌊phase b z a p - phase b z a i⌋ : ℤ)

lemma tilt_change (b : Load n) (z : Vec n) (a p : ZMod n) :
    Change (tilt b z a p) a := by
  intro i j
  refine ⟨((i.val:ℤ)-j.val)*a.val + (n:ℤ) *
    (⌊phase b z a p - phase b z a i⌋ - ⌊phase b z a p - phase b z a j⌋),?_,?_⟩
  · unfold tilt
    push_cast
    field_simp [size_ne n]
    ring
  · push_cast
    simp

lemma strip (he : ε < 1/2) (h₀ : 0 ≤ ε) (h : Separated b z ε)
    (a p i : ZMod n) :
    let w : Vec n := fun j => res z b j + tilt b z a p j
    w i ≤ w p ∧ w p - w i ≤ 2*ε ∧ (i ≠ p → w i < w p) := by
  let d := phase b z a p - phase b z a i
  let w : Vec n := fun j => res z b j + tilt b z a p j
  change w i ≤ w p ∧ w p - w i ≤ 2*ε ∧ (i ≠ p → w i < w p)
  have hd : w p - w i = d - ⌊d⌋ := by
    unfold w tilt
    rw [sub_self,Int.floor_zero,Int.cast_zero]
    unfold d phase res
    ring
  have lo := Int.floor_le d
  have hi := Int.lt_floor_add_one d
  refine ⟨by linarith only [hd,lo],?_,?_⟩
  · by_cases hpi : p = i
    · rw [hpi]; linarith only [h₀]
    have hs : 1-2*ε ≤ |d - ((⌊d⌋+1:ℤ):ℚ)| := h a p i hpi _
    rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr hi)] at hs
    linarith only [hd,hs]
  · intro hi'
    have hs : 1-2*ε ≤ |d - (⌊d⌋:ℚ)| := h a p i hi'.symm _
    rw [abs_of_nonneg (sub_nonneg.mpr lo)] at hs
    linarith only [hd,he,hs]

lemma sufficient (hn : 3 ≤ n) (he : ε < 1/2) (h₀ : 0 ≤ ε) (hb : units b = K)
    (hs : Separated b z ε) (ha : Affordable b z) : (candidates K z ε).card = n^2 := by
  apply (saturated_iff hn he K z).mpr
  intro ℓ p
  let a := ℓ - label b
  let v := tilt b z a p
  let w : Vec n := fun i => res z b i + v i
  have hw (i : ZMod n) : w i = res z b i + v i := rfl
  have hv : Change v a := tilt_change b z a p
  have hp (i : ZMod n) : w i ≤ w p ∧ w p - w i ≤ 2*ε ∧ (i ≠ p → w i < w p) :=
    strip he h₀ hs a p i
  have hwd (i j : ZMod n) : w i - w j ≤ 2*ε :=
    by linarith only [(hp i).1,(hp j).2.1]
  obtain ⟨x,hx,hℓ,hxw⟩ := fitted (z:=z) hn hb hv (cost_suffices he ha hv hw hwd) w
    (fun i => by rw [hw,res]; ring) hwd
  refine ⟨x,hx,by simpa [a] using congrArg (fun t => t + label b) hℓ,?_⟩
  by_contra h
  linarith only [(hp _).2.2 h,crest_iff.mp (pick_mem z x) p,hxw p (pick z x)]

lemma criterion (hn : 3 ≤ n) (he : ε < 1/2) (h₀ : 0 ≤ ε) (hb : units b = K) :
    (candidates K z ε).card = n^2 ↔ Separated b z ε ∧ Affordable b z :=
  ⟨fun hs => ⟨forced_sep hn he hb hs,forced_cost hn he hb hs⟩,
   fun h => sufficient hn he h₀ hb h.1 h.2⟩

/-! ## The budget obstruction -/

lemma cost_sum (b : Load n) (r : Vec n) :
    (∑ i, cost b r i) = (n:ℤ)*units b := by
  have h : (∑ i, edgeFloor r (i-1)) = ∑ i, edgeFloor r i :=
    (Equiv.subRight 1).sum_comp (edgeFloor r)
  simp only [cost,units,Nat.cast_sum,sum_sub_distrib,sum_add_distrib,h,
    add_sub_cancel_right,mul_sum]

lemma budget_tight (hb : units b = K) (hk : K ≤ n) (ha : Affordable b z) (i : ZMod n) :
    cost b (res z b) i = n := by
  have h (i) (_ : i ∈ (univ : Finset (ZMod n))) :
      (n:ℤ) ≤ cost b (res z b) i := ha i
  have hsum : (∑ _i : ZMod n, (n:ℤ)) = ∑ i, cost b (res z b) i := by
    apply le_antisymm (sum_le_sum h)
    rw [cost_sum,hb,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (Int.natCast_nonneg _)
  exact ((sum_eq_sum_iff_of_le h).mp hsum i (mem_univ _)).symm

lemma floor_sum_dvd (hb : units b = K) (hk : K ≤ n) (ha : Affordable b z) :
    (n:ℤ) ∣ ∑ i, edgeFloor (res z b) i := by
  let f := edgeFloor (res z b)
  have h (i : ZMod n) : (f (i+1) : ZMod n) = f i := by
    have he := budget_tight hb hk ha (i+1)
    unfold cost at he
    rw [add_sub_cancel_right] at he
    have he' := congrArg (fun t : ℤ => (t:ZMod n)) he
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,zero_add] at he'
    exact sub_eq_zero.mp he'
  have hall (k : ℕ) : (f k : ZMod n) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,h,ih]
  have hu (i : ZMod n) : (f i : ZMod n) = f 0 := by
    simpa only [ZMod.natCast_zmod_val] using hall i.val
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change ((∑ i, f i : ℤ):ZMod n) = 0
  rw [Int.cast_sum,sum_congr rfl (fun i _ => hu i)]
  simp [ZMod.card,nsmul_eq_mul]

lemma negative_sum_impossible (w : Vec n) (hd : (n:ℤ) ∣ ∑ i, edgeFloor w i) :
    ∀ i, (n:ℚ) * (w i - w (i+1)) = edgeFloor w i := by
  let s := ∑ i, edgeFloor w i
  let g (i : ZMod n) := (n:ℚ)*(w i-w (i+1))
  have hg : (∑ i, g i) = 0 := by
    simp [g,← mul_sum,sum_sub_distrib,sum_shift]
  have hle (i) (_ : i ∈ (univ : Finset (ZMod n))) : (edgeFloor w i:ℚ) ≤ g i :=
    Int.floor_le _
  have h₁ : (s:ℚ) ≤ 0 := by
    rw [← hg]
    unfold s
    rw [Int.cast_sum]
    exact sum_le_sum hle
  have h₂ : 0 < (s:ℚ) + n := by
    have hlt := sum_lt_sum_of_nonempty (s:=univ) (f:=g)
      (g:=fun i => (edgeFloor w i:ℚ)+1) univ_nonempty
      (fun i _ => Int.lt_floor_add_one _)
    rw [hg,sum_add_distrib,← Int.cast_sum,sum_const_site,mul_one] at hlt
    exact hlt
  have h₀ : (s:ℚ) = 0 := by
    by_contra h
    have hneg : s < 0 := by exact_mod_cast lt_of_le_of_ne h₁ h
    have hle' := Int.le_of_dvd (neg_pos.mpr hneg) (dvd_neg.mpr hd)
    have g' : (n:ℚ) ≤ -s := by exact_mod_cast hle'
    linarith only [g',h₂]
  unfold s at h₀
  rw [Int.cast_sum] at h₀
  exact fun i => ((sum_eq_sum_iff_of_le hle).mp (h₀.trans hg.symm) i (mem_univ _)).symm

lemma mass_obstruction (hn : 3 ≤ n) (he : ε < 1/2)
    (hs : (candidates K z ε).card = n^2) : n+1 ≤ K := by
  by_contra! h
  obtain ⟨b,hb,_⟩ := (saturated_iff hn he K z).mp hs 0 0
  have ha := forced_cost hn he (mass hb) hs
  have hd := floor_sum_dvd (mass hb) (by omega) ha
  have eq := negative_sum_impossible (res z b) hd 0
  let q := edgeFloor (res z b) 0
  obtain ⟨x,hx,hℓ,hp⟩ := at_peak hn he hs b q 0
  obtain ⟨t,ht,et⟩ := diff hn ((mass hx).trans (mass hb).symm) z 0 (0+1)
  have hq : (n:ℚ)*(res z x 0-res z x (0+1)) = ((q+t:ℤ):ℚ) := by
    rw [Int.cast_add]
    unfold q
    linarith only [eq,ht]
  have hi := div_int hq (by rw [Int.cast_add,et,hℓ]; ring)
  have e : res z x 0-res z x (0+1) = 0 := by
    apply int_eq (by rw [sub_zero]; exact hi)
    · linarith only [bound hx 0 (0+1),he]
    · linarith only [bound hx (0+1) 0,he]
  exact (hp _ (next_ne hn 0)).ne (sub_eq_zero.mp e).symm

/-! ## An arithmetic obstruction to the accuracy -/

lemma interval_capacity (s : Finset ℕ) (f : ℕ → ℚ) (D : ℚ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ |f i-f j|)
    (u v : ℚ) (h₀ : u ≤ v+D) (hr : ∀ i ∈ s, u ≤ f i ∧ f i ≤ v) :
    (s.card:ℚ)*D ≤ v-u+D := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp only [card_empty,Nat.cast_zero,zero_mul]
      linarith only [h₀]
    obtain ⟨p,hp,hmin⟩ := exists_min_image s f hs
    have hr' (i) (hi : i ∈ s.erase p) : u+D ≤ f i ∧ f i ≤ v := by
      obtain ⟨hip,hi'⟩ := mem_erase.mp hi
      have hgap := h i hi' p hp hip
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin i hi'))] at hgap
      exact ⟨by linarith only [hgap,(hr p hp).1],(hr i hi').2⟩
    have hg := ih _ (erase_ssubset hp)
      (fun i hi j hj => h i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
      (u+D) (by linarith only [(hr p hp).1,(hr p hp).2]) hr'
    rw [← card_erase_add_one hp,Nat.cast_add,Nat.cast_one]
    linarith only [hg]

lemma circle_capacity {l : ℕ} (hl : 2 ≤ l) (f : ℕ → ℚ) (D : ℚ)
    (hf : ∀ i, 0 ≤ f i ∧ f i < 1)
    (h : ∀ i < l, ∀ j < l, i ≠ j → ∀ t : ℤ, D ≤ |f i-f j-t|) :
    (l:ℚ)*D ≤ 1 := by
  have hgap (i) (hi : i ∈ range l) (j) (hj : j ∈ range l) (hij : i ≠ j) :
      D ≤ |f i-f j| := by
    simpa using h i (mem_range.mp hi) j (mem_range.mp hj) hij 0
  have hD : D ≤ 1 := by
    refine (hgap 0 (by simp; omega) 1 (by simp; omega) (by decide)).trans ?_
    rw [abs_le]
    constructor <;> linarith only [(hf 0).1,(hf 0).2,(hf 1).1,(hf 1).2]
  obtain ⟨p,hp,hmin⟩ := exists_min_image (range l) f
    (show (range l).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  have hb (i) (hi : i ∈ range l) : f p ≤ f i ∧ f i ≤ f p + 1 - D := by
    refine ⟨hmin i hi,?_⟩
    by_cases hip : i = p
    · rw [hip]; linarith only [hD]
    have hg := h i (mem_range.mp hi) p (mem_range.mp hp) hip 1
    rw [Int.cast_one,abs_of_neg (by linarith only [(hf i).2,(hf p).1])] at hg
    linarith only [hg]
  have g := interval_capacity _ _ _ hgap _ _ (by linarith) hb
  rw [card_range] at g
  linarith only [g]

lemma scaled_gap (hs : Separated b z ε) (hij : i ≠ j) (hu : IsUnit (i-j))
    (t : ℤ) : (n:ℚ)*(1-2*ε) ≤ |(n:ℚ)*(res z b i - res z b j) - t| := by
  obtain ⟨u,eu⟩ := hu
  let a : ZMod n := ↑u⁻¹ * (-(t:ZMod n))
  have hcast : ((((i.val:ℤ)-j.val)*a.val + t : ℤ):ZMod n) = 0 := by
    push_cast
    simp only [ZMod.natCast_zmod_val,← eu,a,← mul_assoc,Units.mul_inv,
      one_mul,neg_add_cancel]
  let d := (phase b z a i - phase b z a j) - (res z b i-res z b j) + (t:ℚ)/n
  have hd : (n:ℚ)*d = (((i.val:ℤ)-j.val)*a.val + t : ℤ) := by
    unfold d phase res
    push_cast
    field_simp [size_ne n]
    ring
  obtain ⟨k,hk⟩ := div_int hd hcast
  have eq : (n:ℚ)*(res z b i-res z b j) - t =
      (n:ℚ) * (phase b z a i - phase b z a j - k) := by
    rw [← hk]
    unfold d
    field_simp [size_ne n]
    ring
  rw [eq,abs_mul,abs_of_pos (size_pos n)]
  exact mul_le_mul_of_nonneg_left (hs a i j hij k) (size_pos n).le

lemma precision_obstruction (hn : 3 ≤ n) (hs : Separated b z ε) :
    (n:ℚ)*n.minFac*(1-2*ε) ≤ 1 := by
  have hp := (Nat.minFac_prime (n:=n) (by omega)).two_le
  have hu := Nat.minFac_le (n:=n) (by omega)
  let f (i : ℕ) := (n:ℚ)*res z b i
  have hstep (i j : ℕ) (hi : i < n.minFac) (hj : j < i) (t : ℤ) :
      (n:ℚ)*(1-2*ε) ≤ |Int.fract (f i)-Int.fract (f j)-t| := by
    have e : (i:ZMod n) ≠ j := by
      intro e
      have h := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (hi.trans_le hu),
        ZMod.val_natCast_of_lt (hj.trans (hi.trans_le hu))] at h
      omega
    have hu' : IsUnit ((i:ZMod n) - j) := by
      rw [← Nat.cast_sub hj.le,ZMod.isUnit_iff_coprime]
      exact (Nat.coprime_of_lt_minFac (by omega) (by omega)).symm
    have g := scaled_gap hs e hu' (⌊f i⌋-⌊f j⌋+t)
    rw [Int.cast_add,Int.cast_sub] at g
    unfold Int.fract
    unfold f at g ⊢
    convert g using 2
    ring
  have hg : (n.minFac:ℚ)*((n:ℚ)*(1-2*ε)) ≤ 1 := by
    apply circle_capacity hp (fun i => Int.fract (f i)) _
      (fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
    intro i hi j hj hij t
    rcases lt_or_gt_of_ne hij with h|h
    · have g := hstep j i hj h (-t)
      rw [Int.cast_neg,← abs_neg] at g
      convert g using 2
      ring
    · exact hstep i j hi h t
  linarith only [hg]

/-! ## A sharp construction on a linear grid -/

lemma reserve_mass (hk : n+1 ≤ K) : units (reserve n K) = K := by
  have e : reserve n K = (fun i => (if i = 0 then K-n else 0) + 1) := by
    funext i
    by_cases hi : i = 0 <;> simp [reserve,hi]
  rw [e]
  simp only [units,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  omega

omit [NeZero n] in
lemma grid_dvd (hg : Grid n m) (a i j : ℕ) (ha : a < n) (hi : i < n) (hj : j < i)
    (t : ℤ) : ((i:ℤ)-j)*(1+(a:ℤ)*m) - (n:ℤ)*m*t ≠ 0 := by
  intro he
  have hd : ((n*m:ℕ):ℤ) ∣ (((i-j)*(1+a*m):ℕ):ℤ) := by
    use t
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    exact sub_eq_zero.mp he
  exact hg a ha (i-j) (by omega) (by omega) (Int.natCast_dvd_natCast.mp hd)

lemma grid_phase (K : ℕ) (hm : 0 < m) (a i : ZMod n) :
    (n:ℚ)*m*phase (reserve n K) (slopeData n K m) a i =
      (i.val:ℚ)*(1+(a.val:ℚ)*m) := by
  unfold phase slopeData
  field_simp [size_ne n]
  ring

lemma grid_gap (K : ℕ) (hm : 0 < m) (hg : Grid n m)
    (hr : (n:ℚ)*m*(1-2*ε) ≤ 1) (a i j : ZMod n) (h : j.val < i.val) (t : ℤ) :
    1 - 2*ε ≤ |(phase (reserve n K) (slopeData n K m) a i -
      phase (reserve n K) (slopeData n K m) a j) - (t:ℚ)| := by
  let d := ((i.val:ℤ)-j.val)*(1+(a.val:ℤ)*m) - (n:ℤ)*m*t
  have hd : 1 ≤ |d| :=
    Int.one_le_abs (grid_dvd hg _ _ _ a.val_lt i.val_lt h t)
  have hp : 0 < (n:ℚ)*m := mul_pos (size_pos n) (by exact_mod_cast hm)
  apply le_of_mul_le_mul_left _ hp
  apply hr.trans
  rw [← abs_of_pos hp,← abs_mul, mul_sub,mul_sub,grid_phase K hm,grid_phase K hm]
  have e : (i.val:ℚ)*(1+(a.val:ℚ)*m) - j.val*(1+(a.val:ℚ)*m) -
      (n:ℚ)*m*t = d := by
    unfold d
    push_cast
    ring
  rw [e,← Int.cast_abs]
  exact_mod_cast hd

lemma grid_separated (K : ℕ) (hm : 0 < m) (hg : Grid n m)
    (hr : (n:ℚ)*m*(1-2*ε) ≤ 1) :
    Separated (reserve n K) (slopeData n K m) ε := by
  intro a i j hij t
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hij (ZMod.val_injective n e)) with h|h
  · have g := grid_gap K hm hg hr a j i h (-t)
    rw [Int.cast_neg,← abs_neg] at g
    convert g using 2
    ring
  · exact grid_gap K hm hg hr a i j h t

lemma grid_floor (K : ℕ) (hm : 0 < m) (i : ZMod n) :
    let w := res (slopeData n K m) (reserve n K)
    (-1:ℤ) ≤ edgeFloor w i ∧ edgeFloor w i < (n:ℤ) ∧
      (i+1 ≠ 0 → edgeFloor w i = -1) := by
  let w := res (slopeData n K m) (reserve n K)
  have e : edgeFloor w i = ⌊((i.val:ℚ) - (i+1).val) / m⌋ := by
    unfold edgeFloor
    congr 1
    unfold w res slopeData
    field_simp [size_ne n]
    ring
  have hu := i.val_lt
  have hn : (0:ℤ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : (0:ℚ) < m := by exact_mod_cast hm
  have h1 : (1:ℚ) ≤ m := by exact_mod_cast hm
  have et : i+1 = ((i.val+1:ℕ):ZMod n) := by simp
  by_cases h : i.val+1 < n
  · have he : edgeFloor w i = -1 := by
      rw [e,et,ZMod.val_natCast_of_lt h,Nat.cast_add,Nat.cast_one]
      apply Int.floor_eq_iff.mpr
      rw [Int.cast_neg,Int.cast_one,le_div_iff₀ hp,div_lt_iff₀ hp]
      constructor <;> linarith only [hp,h1]
    change -1 ≤ edgeFloor w i ∧ edgeFloor w i < (n:ℤ) ∧ _
    exact ⟨he.ge,by omega,fun _ => he⟩
  · have ht : i+1 = 0 := by rw [et,show i.val+1=n by omega,ZMod.natCast_self]
    refine ⟨?_,?_,fun hne => (hne ht).elim⟩
    · change -1 ≤ edgeFloor w i
      rw [e,ht,ZMod.val_zero,Nat.cast_zero,sub_zero,Int.le_floor,Int.cast_neg,
        Int.cast_one]
      exact le_trans (by norm_num : (-1:ℚ) ≤ 0) (by positivity)
    · change edgeFloor w i < (n:ℤ)
      rw [e,ht,ZMod.val_zero,Nat.cast_zero,sub_zero,Int.floor_lt,Int.cast_natCast,
        div_lt_iff₀ hp]
      exact lt_of_lt_of_le (by exact_mod_cast hu)
        (le_mul_of_one_le_right (size_pos n).le h1)

lemma grid_affordable (hk : n+1 ≤ K) (hm : 0 < m) :
    Affordable (reserve n K) (slopeData n K m) := by
  let w := res (slopeData n K m) (reserve n K)
  change ∀ i, (n:ℤ) ≤ (n:ℤ) * reserve n K i + edgeFloor w i - edgeFloor w (i-1)
  intro i
  have lo : -1 ≤ edgeFloor w i := (grid_floor K hm i).1
  by_cases h : i = 0
  · have up : edgeFloor w (i-1) < (n:ℤ) := (grid_floor K hm (i-1)).2.1
    have h₂ : (2:ℤ) ≤ reserve n K i := by
      simp only [reserve,h,ite_true]
      omega
    have := mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg n)
    omega
  · have hp : edgeFloor w (i-1) = -1 :=
      (grid_floor K hm (i-1)).2.2 (by rwa [sub_add_cancel])
    rw [reserve,ite_eq_right h,Nat.cast_one,mul_one,hp]
    omega

lemma grid_tight (hn : 3 ≤ n) (hm : 0 < m) (hg : Grid n m) (hk : n+1 ≤ K)
    (h₀ : 0 ≤ ε) (he : ε < 1/2) (hr : (n:ℚ)*m*(1-2*ε) ≤ 1) :
    (candidates K (slopeData n K m) ε).card = n^2 :=
  sufficient hn he h₀ (reserve_mass hk) (grid_separated K hm hg hr) (grid_affordable hk hm)

omit [NeZero n] in
lemma grid_of_power {u : ℕ} (h : n = m^u) : Grid n m := by
  intro a _ t ht ht' hd
  have hg : (1 + a*m).Coprime m := by
    rw [Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hc : n.Coprime (1+a*m) := by
    rw [h]
    exact (hg.pow_right u).symm
  have hdiv := hc.dvd_of_dvd_mul_right ((dvd_mul_right n m).trans hd)
  exact ht'.not_ge (Nat.le_of_dvd ht hdiv)

lemma obstructions (hn : 3 ≤ n) (he : ε < 1/2) (h : Saturates n K ε) :
    n+1 ≤ K ∧ (n:ℚ)*n.minFac*(1-2*ε) ≤ 1 := by
  obtain ⟨z,hs⟩ := h
  have hk := mass_obstruction hn he hs
  exact ⟨hk,precision_obstruction hn (forced_sep hn he (reserve_mass hk) hs)⟩

lemma mass_threshold (hn : 3 ≤ n) (K : ℕ) :
    (∃ ε : ℚ, 0 ≤ ε ∧ ε < 1/2 ∧ Saturates n K ε) ↔ n+1 ≤ K := by
  constructor
  · rintro ⟨ε,_,he,h⟩
    exact (obstructions hn he h).1
  · intro hk
    let ε := (1 - 1 / ((n:ℚ)*n))/2
    have hpos := size_pos n
    have hu : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnn := mul_pos hpos hpos
    have h₁ : 1 / ((n:ℚ)*n) ≤ 1 :=
      (div_le_iff₀ hnn).mpr (by nlinarith only [hu])
    have h₀ : 0 ≤ ε := by unfold ε; linarith only [h₁]
    have he : ε < 1/2 := by
      unfold ε
      linarith only [div_pos (one_pos : (0:ℚ)<1) hnn]
    refine ⟨ε,h₀,he,slopeData n K n,grid_tight hn (by omega)
      (grid_of_power (u:=1) (pow_one n).symm) hk h₀ he ?_⟩
    unfold ε
    apply le_of_eq
    field_simp [size_ne n]
    ring

lemma prime_power {p k : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hnp : n = p^k)
    (h₀ : 0 ≤ ε) (he : ε < 1/2) :
    Saturates n K ε ↔ n+1 ≤ K ∧ (n:ℚ)*p*(1-2*ε) ≤ 1 := by
  constructor
  · intro h
    have hmf : n.minFac = p := by
      rw [hnp]
      exact hp.pow_minFac (by rintro rfl; rw [pow_zero] at hnp; omega)
    simpa only [hmf] using obstructions hn he h
  · rintro ⟨hk,hr⟩
    exact ⟨slopeData n K p,grid_tight hn hp.pos (grid_of_power hnp) hk h₀ he hr⟩

theorem solution : ScanSaturationTarget := by
  intro n _ hn K
  exact ⟨fun _ _ _ hb h₀ he => criterion hn he h₀ hb,
    fun _ _ he => obstructions hn he,
    fun _ _ hm hg hk h₀ he => grid_tight hn hm hg hk h₀ he,
    mass_threshold hn K,fun _ _ hp hnp _ h₀ he => prime_power hn hp hnp h₀ he⟩

end ScanSaturation
