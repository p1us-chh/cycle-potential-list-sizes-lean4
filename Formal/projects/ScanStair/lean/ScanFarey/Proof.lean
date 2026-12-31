module

public import ScanFarey.Target
public import ScanSaturation.Proof
import Mathlib.Tactic

@[expose] public section

namespace ScanFarey
open Finset OutletScan CriticalScan ScanSaturation

set_option maxHeartbeats 1200000

variable {n d p K : ℕ} [NeZero n] {D ε : ℚ}

/-! ## Rounding a system of integral differences to a small denominator -/

def Rounds (n : ℕ) (D : ℚ) (d p : ℕ) : Prop :=
  ∀ (a : ℕ), 0 < a → a ≤ n → ∀ z : ℤ,
      (z:ℚ)+a*D ≤ 0 → (d:ℤ)*z + a*p ≤ 0

abbrev Weights (n : ℕ) := ZMod n → ZMod n → ℤ

def liftWeight (W : Weights n) (d p : ℕ) (i j : ZMod n) :=
  if i=j then (0:ℤ) else d*W i j+p

def height (W : Weights n) (d p : ℕ) : ℕ → ZMod n → ℤ
  | 0 => fun _ => 0
  | k+1 => fun i => univ.sup' univ_nonempty
      (fun j => height W d p k j + liftWeight W d p i j)

lemma round_fraction (n : ℕ) [NeZero n] (hp : 0 < D) (hb : D ≤ 1) :
    ∃ d p, d ≤ n ∧ 0 < p ∧ p ≤ d ∧ D ≤ (p:ℚ)/d ∧ Rounds n D d p := by
  let g (a : ℕ) : ℤ := ⌈(a:ℚ)*D⌉
  let f (a : ℕ) : ℚ := g a / (a:ℚ)
  obtain ⟨d,hd,hm⟩ := exists_min_image (Icc 1 n) f
    ⟨1,mem_Icc.mpr ⟨le_rfl,NeZero.pos n⟩⟩
  obtain ⟨hd,hn⟩ := mem_Icc.mp hd
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  have eg : (d:ℚ)*D ≤ g d := Int.le_ceil _
  have hg : 0 < g d := by
    exact_mod_cast (show (0:ℚ) < g d from lt_of_lt_of_le (by positivity) eg)
  have hu : g d ≤ (d:ℤ) := Int.ceil_le.mpr (by push_cast; nlinarith)
  refine ⟨d,(g d).toNat,hn,by omega,by omega,?_,?_⟩
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg hg.le]
    exact (le_div_iff₀ hd').mpr (by linarith)
  intro a ha ha' z hz
  have he : (g d:ℚ)/d ≤ (g a:ℚ)/a := hm a (mem_Icc.mpr ⟨ha,ha'⟩)
  have h1 := (div_le_div_iff₀ hd' (show (0:ℚ)<a by positivity)).mp he
  have h2 : g a ≤ -z := Int.ceil_le.mpr (by push_cast; linarith)
  rw [Int.toNat_of_nonneg hg.le]
  have h3 : g d*a ≤ g a*d := by exact_mod_cast h1
  linarith only [h3,mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg d)]

lemma round_exact (n d p : ℕ) (hd : 0 < d) : Rounds n ((p:ℚ)/d) d p := by
  intro a _ _ z h
  have ht := mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ d by positivity)
  field_simp [show (d:ℚ) ≠ 0 by positivity] at ht
  exact_mod_cast (show (d:ℚ)*z+a*p ≤ 0 by linarith)

variable {W : Weights n} {u : Vec n}

lemma step_le (W : Weights n) (d p k : ℕ) (i j : ZMod n) :
    height W d p k j + liftWeight W d p i j ≤ height W d p (k+1) i :=
  by
    rw [height]
    exact le_sup' (fun x => height W d p k x + liftWeight W d p i x) (mem_univ j)

lemma step_mono (W : Weights n) (d p k : ℕ) (i : ZMod n) :
    height W d p k i ≤ height W d p (k+1) i := by
  simpa only [liftWeight,ite_true,add_zero] using step_le W d p k i i

lemma predecessor {k : ℕ} {i : ZMod n}
    (h : height W d p k i < height W d p (k+1) i) :
    ∃ j, i ≠ j ∧ height W d p (k+1) i =
      height W d p k j + d*W i j+p ∧
      (∀ l, k=l+1 → height W d p l j < height W d p k j) := by
  obtain ⟨j,_,he⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty
    (fun j => height W d p k j + liftWeight W d p i j)
  change height W d p (k+1) i = _ at he
  have hn : i ≠ j := by
    rintro rfl
    simp [liftWeight] at he
    exact h.ne he.symm
  refine ⟨j,hn,by rw [he,liftWeight,ite_eq_right hn,add_assoc],?_⟩
  intro l hl
  subst k
  linarith only [he,h,step_le W d p l i j]

lemma witnesses (hr : Rounds n D d p)
    (hw : ∀ i j, i ≠ j → (W i j:ℚ)+D ≤ u i-u j)
    (k : ℕ) (hk : k+1 ≤ n) (i : ZMod n)
    (h : height W d p k i < height W d p (k+1) i) :
    ∃ A : Finset (ZMod n), A.card=k+1 ∧ i ∉ A ∧
      ∀ x ∈ A, ∃ (a : ℕ) (z : ℤ), 0 < a ∧ a ≤ k+1 ∧
        (z:ℚ)+a*D ≤ u i-u x ∧
        height W d p (k+1) i ≤ height W d p k x + (d:ℤ)*z + a*p := by
  induction k generalizing i with
  | zero =>
    obtain ⟨j,hj,he,_⟩ := predecessor h
    refine ⟨{j},by simp,by simpa using hj,?_⟩
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨1,W i x,by omega,le_rfl,by simpa using hw i x hj,by simpa using he.le⟩
  | succ k ih =>
    obtain ⟨j,hj,he,hprev⟩ := predecessor h
    obtain ⟨A,ha,hj',hA⟩ := ih (by omega) j (hprev k rfl)
    have step (x) (hx : x ∈ insert j A) :
        ∃ (a : ℕ) (z : ℤ), 0 < a ∧ a ≤ k+1+1 ∧
          (z:ℚ)+a*D ≤ u i-u x ∧
          height W d p (k+1+1) i ≤ height W d p (k+1) x + (d:ℤ)*z + a*p := by
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨1,W i x,by omega,by omega,by simpa using hw i x hj,by simpa using he.le⟩
      obtain ⟨a,z,h₁,h₂,h₃,h₄⟩ := hA x hx
      refine ⟨a+1,z+W i j,by omega,by omega,?_,?_⟩
      · push_cast; linarith only [h₃,hw i j hj]
      · push_cast; linarith only [he,h₄,step_mono W d p k x]
    refine ⟨insert j A,by rw [card_insert_of_notMem hj',ha],?_,step⟩
    intro hi
    obtain ⟨a,z,h₁,h₂,h₃,h₄⟩ := step i hi
    rw [sub_self] at h₃
    linarith only [h,h₄,hr a h₁ (h₂.trans hk) z h₃]

lemma embed (hr : Rounds n D d p)
    (hw : ∀ i j, i ≠ j → (W i j:ℚ)+D ≤ u i-u j) :
    ∃ X : ZMod n → ℤ, ∀ i j, i ≠ j → (d:ℤ)*W i j+p ≤ X i-X j := by
  let k := n-1
  have hk : k+1=n := Nat.sub_add_cancel (NeZero.pos n)
  refine ⟨height W d p k,fun i j hij => ?_⟩
  have hs : height W d p (k+1) i ≤ height W d p k i := by
    by_contra! h
    obtain ⟨A,ha,hi,_⟩ := witnesses hr hw k hk.le i h
    have h' := card_le_univ (insert i A)
    rw [card_insert_of_notMem hi,ha,hk,ZMod.card] at h'
    omega
  have e := step_le W d p k i j
  rw [liftWeight,ite_eq_right hij] at e
  omega

/-! ## Eliminating the load -/

def descent (F : ZMod n → ℤ) (i : ZMod n) :=
  if F i%n < F (i-1)%n then (1:ℤ) else 0

def due (F : ZMod n → ℤ) (i : ZMod n) :=
  1 + descent F i + F (i-1)/n - F i/n

lemma due_le (F : ZMod n → ℤ) (i : ZMod n) (k : ℕ) :
    due F i ≤ k ↔ (n:ℤ) ≤ (n:ℤ)*k + F i-F (i-1) := by
  let x := F i
  let y := F (i-1)
  have hn : 0 < (n:ℤ) := by exact_mod_cast NeZero.pos n
  have hx := Int.emod_add_mul_ediv x n
  have hy := Int.emod_add_mul_ediv y n
  have hr : -(n:ℤ) < x%n-y%n ∧ x%n-y%n < n := by
    have := Int.emod_lt_of_pos x hn
    have := Int.emod_nonneg x hn.ne'
    have := Int.emod_lt_of_pos y hn
    have := Int.emod_nonneg y hn.ne'
    omega
  unfold due descent
  change 1+(if x%n < y%n then (1:ℤ) else 0)+y/n-x/n ≤ k ↔ (n:ℤ) ≤ n*k+x-y
  split
  · next h =>
    constructor
    · intro e
      linarith only [hx,hy,hr.1,mul_le_mul_of_nonneg_left e hn.le]
    · intro e
      by_contra! h'
      have e' : (k:ℤ) ≤ 1+y/n-x/n := by omega
      linarith only [hx,hy,h,e,mul_le_mul_of_nonneg_left e' hn.le]
  · next h =>
    constructor
    · intro e
      linarith only [hx,hy,h,mul_le_mul_of_nonneg_left e hn.le]
    · intro e
      by_contra! h'
      have e' : (k:ℤ) ≤ y/n-x/n := by omega
      linarith only [hx,hy,hr.2,e,mul_le_mul_of_nonneg_left e' hn.le]

lemma bill (F : ZMod n → ℤ) : (∑ i,due F i) = n + ∑ i, descent F i := by
  have h : (∑ i,F (i-1)/n) = ∑ i,F i/n := (Equiv.subRight 1).sum_comp (fun i => F i/n)
  unfold due
  simp only [sum_sub_distrib,sum_add_distrib,h,add_sub_cancel_right,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul,mul_one]

lemma count (Y : Placement n d) : (∑ i,descent (slopes Y) i) = falls Y := by
  unfold falls descent
  rw [card_eq_sum_ones,sum_filter,Nat.cast_sum]
  simp

lemma paid (Y : Placement n d) : (∑ i,due (slopes Y) i) = ((n+falls Y:ℕ):ℤ) := by
  rw [bill,count,Nat.cast_add]

omit [NeZero n] in
lemma slope_range (Y : Placement n d) (hd : 0 < d) (i : ZMod n) :
    -(n:ℤ) ≤ slopes Y i ∧ slopes Y i < n := by
  have hx : ((Y i).val:ℤ) < (n:ℤ)*d := by exact_mod_cast (Y i).isLt
  have hy : ((Y (i+1)).val:ℤ) < (n:ℤ)*d := by exact_mod_cast (Y (i+1)).isLt
  have hd' : 0 < (d:ℤ) := by positivity
  unfold slopes
  rw [Int.le_ediv_iff_mul_le hd',Int.ediv_lt_iff_lt_mul hd']
  rw [neg_mul]
  omega

lemma fund (Y : Placement n d) (hd : 0 < d) (hb : n+falls Y ≤ K) :
    ∃ b : Load n, units b=K ∧ ∀ i, due (slopes Y) i ≤ b i := by
  have hn : 0 < (n:ℤ) := by exact_mod_cast NeZero.pos n
  have pos (i) : 0 ≤ due (slopes Y) i := by
    have hm : -1 ≤ slopes Y (i-1)/n := by
      rw [Int.le_ediv_iff_mul_le hn,neg_one_mul]
      exact (slope_range Y hd _).1
    have hp : slopes Y i/n < 1 := by
      rw [Int.ediv_lt_iff_lt_mul hn,one_mul]
      exact (slope_range Y hd _).2
    unfold due descent
    split <;> omega
  let b : Load n := fun i => (due (slopes Y) i).toNat +
    if i=0 then K-(n+falls Y) else 0
  have he : ∑ i,(due (slopes Y) i).toNat = n+falls Y := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    simp only [Int.toNat_of_nonneg (pos _)]
    exact paid Y
  refine ⟨b,?_,?_⟩
  · unfold units b
    rw [sum_add_distrib,he,sum_ite_eq',ite_eq_left (mem_univ _)]
    omega
  · intro i
    unfold b
    omega

variable {b : Load n} {z : Vec n}

def coord (Y : Placement n d) (i : ZMod n) : ℚ :=
  (Y i).val / ((n:ℚ)*d)

lemma coord_edge (Y : Placement n d) (hd : 0 < d) (i : ZMod n) :
    edgeFloor (coord Y) i = slopes Y i := by
  rw [edgeFloor,← Int.natCast_mul_floor_div_cancel hd.ne']
  have he : (d:ℚ)*(n*((coord Y i)-(coord Y (i+1)))) =
      (((Y i).val:ℤ)-(Y (i+1)).val:ℤ) := by
    unfold coord
    push_cast
    field_simp [size_ne n]
  rw [he,Int.floor_intCast]
  rfl

def axis (a i j : ZMod n) : ℤ := ((i.val:ℤ)-j.val)*a.val

def scaled (b : Load n) (z : Vec n) (i : ZMod n) := (n:ℚ)*res z b i

lemma phase_eq (b : Load n) (z : Vec n) (a i j : ZMod n) (t : ℤ) :
    (n:ℚ)*(phase b z a i-phase b z a j-t) =
      scaled b z i-scaled b z j + axis a i j - (n:ℚ)*t := by
  unfold phase scaled res axis
  push_cast
  field_simp [size_ne n]
  ring

omit [NeZero n] in
lemma clear_aux {Y : Placement n d} (hc : Clear Y p) (hd : 0 < d)
    (a i j : ZMod n) (hne : i ≠ j) (k : ℤ) :
    (p:ℤ) ≤ |((Y i).val:ℤ)-(Y j).val + d*axis a i j - (n*d:ℤ)*k| := by
  have h (i j : ZMod n) (e : i ≠ j) (t : ℤ)
      (h' : 0 ≤ ((Y i).val:ℤ)-(Y j).val + d*axis a i j - (n*d:ℤ)*t) :
      (p:ℤ) ≤ ((Y i).val:ℤ)-(Y j).val + d*axis a i j - (n*d:ℤ)*t := by
    have mod_le (w : ℤ) (hw : 0 ≤ w) : w%(n*d:ℤ) ≤ w := by
      have ht : 0 ≤ w/(n*d:ℤ) := Int.ediv_nonneg hw (by positivity)
      linarith only [Int.emod_add_mul_ediv w (n*d:ℤ),
        mul_nonneg (show (0:ℤ) ≤ n*d by positivity) ht]
    apply le_trans _ (mod_le _ h')
    rw [Int.sub_mul_emod_self_left,axis,← mul_assoc]
    exact hc a i j e
  rcases le_total 0 (((Y i).val:ℤ)-(Y j).val + d*axis a i j - (n*d:ℤ)*k) with he|he
  · rw [abs_of_nonneg he]
    exact h i j hne k he
  · rw [abs_of_nonpos he]
    have e : -(((Y i).val:ℤ)-(Y j).val + d*axis a i j - (n*d:ℤ)*k) =
        ((Y j).val:ℤ)-(Y i).val + d*axis a j i - (n*d:ℤ)*(-k) := by
      unfold axis; ring
    rw [e]
    exact h j i hne.symm _ (e ▸ neg_nonneg.mpr he)

lemma clear_fits (hn : 3 ≤ n) (h₀ : 0 ≤ ε) (he : ε < 1/2)
    (hd : 0 < d) (hp : (d:ℚ)*(n*(1-2*ε)) ≤ p) (h : Feasible n K d p) :
    Saturates n K ε := by
  obtain ⟨Y,hc,hb⟩ := h
  obtain ⟨b,hm,ha⟩ := fund Y hd hb
  let z : Vec n := fun i => scan b i-coord Y i
  have e : res z b = coord Y := by funext i; simp [res,z]
  refine ⟨z,sufficient hn he h₀ hm ?_ ?_⟩
  · intro a i j hne k
    have hsc (i) : (d:ℚ)*scaled b z i = (Y i).val := by
      rw [scaled,e,coord]
      field_simp [size_ne n]
    have hf : ((p:ℚ)) ≤ |(d:ℚ)*(n*(phase b z a i-phase b z a j-k))| := by
      rw [phase_eq]
      have hq :
          (d:ℚ)*(scaled b z i-scaled b z j+axis a i j-(n:ℚ)*k) =
          ((((Y i).val:ℤ)-(Y j).val+d*axis a i j-(n*d:ℤ)*k:ℤ):ℚ) := by
        push_cast
        linarith only [hsc i,hsc j]
      rw [hq]
      exact_mod_cast clear_aux hc hd a i j hne k
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < (d:ℚ) by positivity),
      abs_of_pos (size_pos n)] at hf
    exact (le_of_mul_le_mul_left
      (le_of_mul_le_mul_left (hp.trans hf) (by positivity)) (size_pos n))
  · change ∀ i, (n:ℤ) ≤ n*b i + edgeFloor (res z b) i - edgeFloor (res z b) (i-1)
    intro i
    rw [e,coord_edge Y hd,coord_edge Y hd]
    exact (due_le _ _ _).mp (ha i)

/-! ## Simultaneous preservation of the shears and the local slopes -/

def Blocked (i j : ZMod n) (w : ℤ) : Prop :=
  IsUnit (i-j) ∨ ∃ (a : ZMod n) (k : ℤ), w=(n:ℤ)*k-axis a i j

lemma blocked_bound (hs : Separated b z ε) {i j : ZMod n} (hne : i ≠ j)
    {w : ℤ} (hw : Blocked i j w) :
    (n:ℚ)*(1-2*ε) ≤ |scaled b z i-scaled b z j - w| := by
  rcases hw with e|⟨a,k,rfl⟩
  · simpa only [scaled,mul_sub] using scaled_gap hs hne e w
  have ht := mul_le_mul_of_nonneg_left (hs a i j hne k) (size_pos n).le
  rw [← abs_of_pos (size_pos n),← abs_mul,phase_eq] at ht
  push_cast
  rw [show scaled b z i-scaled b z j-(n*k-(axis a i j:ℚ)) =
      scaled b z i-scaled b z j+axis a i j-(n:ℚ)*k by ring]
  simpa only [abs_of_pos (size_pos n)] using ht

lemma round_constraints (hs : Separated b z ε) (hd : 0 < d)
    (hr : Rounds n ((n:ℚ)*(1-2*ε)) d p) :
    ∃ X : ZMod n → ℤ, ∀ i j, i ≠ j → ∀ w : ℤ, Blocked i j w →
      (w:ℚ) ≤ scaled b z i-scaled b z j → (d:ℤ)*w+p ≤ X i-X j := by
  let u := scaled b z
  have choose_edge (i j : ZMod n) :
      ∃ w : ℤ, (Blocked i j w ∧ (w:ℚ) ≤ u i-u j) ∧
        ∀ v : ℤ, (Blocked i j v ∧ (v:ℚ) ≤ u i-u j) → v ≤ w := by
    apply Int.exists_greatest_of_bdd
    · exact ⟨⌊u i-u j⌋,fun _ h => Int.le_floor.mpr h.2⟩
    let r := ⌊(u i-u j+axis 0 i j)/n⌋
    refine ⟨(n:ℤ)*r-axis 0 i j,Or.inr ⟨0,r,rfl⟩,?_⟩
    have he : (r:ℚ)*n ≤ u i-u j+axis 0 i j :=
      (le_div_iff₀ (size_pos n)).mp (Int.floor_le _)
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linarith only [he]
  choose W hW maxW using choose_edge
  have h (i j) (e : i ≠ j) : (W i j:ℚ)+(n:ℚ)*(1-2*ε) ≤ u i-u j := by
    have hgap := blocked_bound hs e (hW i j).1
    have hl : 0 ≤ scaled b z i-scaled b z j-W i j := sub_nonneg.mpr (hW i j).2
    rw [abs_of_nonneg hl] at hgap
    unfold u
    linarith only [hgap]
  obtain ⟨X,hX⟩ := embed hr h
  refine ⟨X,fun i j e w hw he => ?_⟩
  exact le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (maxW i j w ⟨hw,he⟩) (by positivity)) _) (hX i j e)

def reduced (X : ZMod n → ℤ) (hd : 0 < d) : Placement n d :=
  fun i => ⟨(X i%(n*d:ℤ)).toNat,by
    have hp : (0:ℤ) < n*d := by exact_mod_cast Nat.mul_pos (NeZero.pos n) hd
    rw [Int.toNat_lt (Int.emod_nonneg _ hp.ne'),Nat.cast_mul]
    exact Int.emod_lt_of_pos _ hp⟩

lemma reduced_eq (X : ZMod n → ℤ) (hd : 0 < d) (i : ZMod n) :
    ((reduced X hd i).val:ℤ) = X i-(n*d:ℤ)*(X i/(n*d:ℤ)) := by
  change ((X i%(n*d:ℤ)).toNat:ℤ)=_
  have hp : (0:ℤ) < n*d := by exact_mod_cast Nat.mul_pos (NeZero.pos n) hd
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  linarith only [Int.emod_add_mul_ediv (X i) (n*d:ℤ)]

def Lifts (X : ZMod n → ℤ) (u : Vec n) (d p : ℕ) :=
  ∀ i j, i ≠ j → ∀ w : ℤ, Blocked i j w →
    (w:ℚ) ≤ u i-u j → (d:ℤ)*w+p ≤ X i-X j

variable {X : ZMod n → ℤ}

lemma reduced_clear (hd : 0 < d) (hp : 0 < p) (h : Lifts X u d p) :
    Clear (reduced X hd) p := by
  intro a i j hij
  let Y := reduced X hd
  let e : ℤ := ((Y i).val:ℤ)-(Y j).val+(d:ℤ)*axis a i j
  let M := (n*d:ℤ)
  let t : ℤ := e/M+X i/M-X j/M
  let w : ℤ := n*t-axis a i j
  have eq : e%M = X i-X j-d*w := by
    have he := Int.emod_add_mul_ediv e M
    have ex : e = X i-X j-M*(X i/M-X j/M)+d*axis a i j := by
      unfold e Y
      rw [reduced_eq,reduced_eq]
      unfold M
      ring
    unfold w t
    have hm : (d:ℤ)*n = M := by unfold M; ring
    have hm' : (d:ℤ)*n*(e/M+X i/M-X j/M)=M*(e/M+X i/M-X j/M) := by rw [hm]
    linarith only [ex,he,hm']
  have e0 : (p:ℤ) ≤ e%M := by
    rcases le_total (w:ℚ) (u i-u j) with hw|hw
    · have he := h i j hij w (Or.inr ⟨a,t,rfl⟩) hw
      omega
    · have hb : Blocked j i (-w) := by
        right
        refine ⟨a,-t,?_⟩
        unfold w axis
        ring
      have he := h j i hij.symm _ hb (by push_cast; linarith)
      have hz := Int.emod_nonneg e (show M ≠ 0 by unfold M; exact_mod_cast (Nat.mul_pos (NeZero.pos n) hd).ne')
      linarith
  simpa only [e,M,axis,← mul_assoc,Y] using e0

lemma reduced_edge (hn : 3 ≤ n) (hd : 0 < d) (hp : 0 < p)
    (h : Lifts X (scaled b z) d p) (i : ZMod n) :
    slopes (reduced X hd) i % n = edgeFloor (res z b) i % n := by
  let F := edgeFloor (res z b) i
  have e : F = ⌊scaled b z i-scaled b z (i+1)⌋ := by
    simp only [F,edgeFloor,mul_sub,scaled]
  have f1 : (F:ℚ) ≤ scaled b z i-scaled b z (i+1) := e.symm ▸ Int.floor_le _
  have f2 : scaled b z i-scaled b z (i+1) < (F:ℚ)+1 := e.symm ▸ Int.lt_floor_add_one _
  have e1 := h i (i+1) (next_ne hn i).symm F (Or.inl (by simp)) f1
  have e2 := h (i+1) i (next_ne hn i) (-(F+1)) (Or.inl (by simp))
    (by push_cast; linarith)
  let r := X i/(n*d:ℤ)-X (i+1)/(n*d:ℤ)
  have hh : slopes (reduced X hd) i = F-n*r := by
    unfold slopes
    rw [reduced_eq,reduced_eq]
    have hdp : 0 < (d:ℤ) := by positivity
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hdp]
      unfold r
      linarith only [e2,show 0 < (p:ℤ) by exact_mod_cast hp]
    · rw [Int.le_ediv_iff_mul_le hdp]
      unfold r
      linarith only [e1,show 0 < (p:ℤ) by exact_mod_cast hp]
  rw [hh,Int.sub_mul_emod_self_left]


lemma transfer (hn : 3 ≤ n) (he : ε < 1/2) (h : Saturates n K ε)
    (hd : 0 < d) (hp : 0 < p) (hr : Rounds n ((n:ℚ)*(1-2*ε)) d p) :
    Feasible n K d p := by
  have hm := reserve_mass (obstructions hn he h).1
  obtain ⟨z,hz⟩ := h
  have hs := forced_sep hn he hm hz
  have ha := forced_cost hn he hm hz
  obtain ⟨X,hx⟩ := round_constraints hs hd hr
  let Y := reduced X hd
  let F := edgeFloor (res z (reserve n K))
  have hX : Lifts X (scaled (reserve n K) z) d p := hx
  refine ⟨Y,reduced_clear hd hp hX,?_⟩
  have hc (i) : descent (slopes Y) i = descent F i := by
    unfold descent F Y
    rw [reduced_edge hn hd hp hX,reduced_edge hn hd hp hX]
  have hb (i : ZMod n) : due F i ≤ reserve n K i :=
    (due_le F i _).mpr (ha i)
  have e : ((n+falls Y:ℕ):ℤ) ≤ (K:ℤ) := calc
    _ = ∑ i, due F i := by
      rw [← paid,bill,bill]
      exact congrArg (fun v : ℤ => (n:ℤ)+v) (sum_congr rfl (fun i _ => hc i))
    _ ≤ ∑ i, (reserve n K i:ℤ) := sum_le_sum (fun i _ => hb i)
    _ = K := by rw [← Nat.cast_sum,← units,hm]
  exact_mod_cast e

lemma radius_eq (n : ℕ) [NeZero n] (hd : 0 < d) (p : ℕ) :
    (n:ℚ)*(1-2*radius n d p) = (p:ℚ)/d := by
  unfold radius
  field_simp [size_ne n]
  ring

lemma radius_range (n : ℕ) [NeZero n] (hp : 0 < p) (hpd : p ≤ d) :
    0 ≤ radius n d p ∧ radius n d p < 1/2 := by
  have hd := hp.trans_le hpd
  have h : (p:ℚ) ≤ n*d := by
    exact_mod_cast (hpd.trans (Nat.le_mul_of_pos_left d (NeZero.pos n)))
  have hn := NeZero.pos n
  have a : (0:ℚ) < p/((n:ℚ)*d) := by positivity
  have b : (p:ℚ)/(n*d) ≤ 1 := (div_le_one (by positivity)).mpr h
  unfold radius
  constructor <;> linarith

lemma radius_cmp (n : ℕ) [NeZero n] (hd : 0 < d) (p : ℕ) (ε : ℚ) :
    radius n d p ≤ ε ↔ (d:ℚ)*(n*(1-2*ε)) ≤ p := by
  have he := radius_eq n hd p
  have hn := size_pos n
  rw [mul_comm (d:ℚ),← le_div_iff₀ (show 0 < (d:ℚ) by positivity),← he]
  rw [mul_le_mul_iff_right₀ hn]
  constructor <;> intro h <;> linarith

lemma exact_grid (hn : 3 ≤ n) (hp : 0 < p) (hpd : p ≤ d) (K : ℕ) :
    Saturates n K (radius n d p) ↔ Feasible n K d p := by
  have hd := hp.trans_le hpd
  obtain ⟨h₀,he⟩ := radius_range n hp hpd
  constructor
  · intro h
    apply transfer hn he h hd hp
    rw [radius_eq _ hd]
    exact round_exact _ _ _ hd
  · exact clear_fits hn h₀ he hd ((radius_cmp n hd p _).mp le_rfl)

lemma one_fall (hn : 3 ≤ n) (hp : 0 < p) (hpd : p ≤ d) :
    Saturates n (n+1) (radius n d p) ↔
      ∃ Y : Placement n d, Clear Y p ∧ falls Y=1 := by
  rw [exact_grid hn hp hpd]
  constructor
  · rintro ⟨Y,hc,hY⟩
    have h : Saturates n (n+falls Y) (radius n d p) :=
      (exact_grid hn hp hpd _).mpr ⟨Y,hc,le_rfl⟩
    have he := (obstructions hn (radius_range n hp hpd).2 h).1
    exact ⟨Y,hc,by omega⟩
  · rintro ⟨Y,hc,he⟩
    exact ⟨Y,hc,by omega⟩

lemma frontier (hn : 3 ≤ n) (K : ℕ) (h₀ : 0 ≤ ε) (he : ε < 1/2) :
    Saturates n K ε ↔ ∃ d p, d ≤ n ∧ 0 < p ∧ p ≤ d ∧
      Feasible n K d p ∧ radius n d p ≤ ε := by
  constructor
  · intro h
    have hd : 0 < (n:ℚ)*(1-2*ε) := mul_pos (size_pos n) (by linarith)
    have hu : (n:ℚ)*(1-2*ε) ≤ 1 := by
      have hp : (1:ℚ) ≤ n.minFac := by
        exact_mod_cast Nat.minFac_pos n
      have ho := (obstructions hn he h).2
      linarith only [mul_le_mul_of_nonneg_right hp hd.le,ho]
    obtain ⟨d,p,hnd,hp,hpd,hd',hr⟩ := round_fraction n hd hu
    have hpos := hp.trans_le hpd
    refine ⟨d,p,hnd,hp,hpd,transfer hn he h hpos hp hr,(radius_cmp n hpos p ε).mpr ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hd'
  · rintro ⟨d,p,_,hp,hpd,hf,hr⟩
    have hd := hp.trans_le hpd
    exact clear_fits hn h₀ he hd ((radius_cmp n hd p ε).mp hr) hf

lemma optimum (hn : 3 ≤ n) (K : ℕ) (hk : n+1 ≤ K) :
    ∃ d p, d ≤ n ∧ 0 < p ∧ p ≤ d ∧ Feasible n K d p ∧
      ∀ ε : ℚ, 0 ≤ ε → ε < 1/2 → (Saturates n K ε ↔ radius n d p ≤ ε) := by
  classical
  let A := ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun v : ℕ × ℕ =>
    v.2 ≤ v.1 ∧ Feasible n K v.1 v.2)
  have mem (d p : ℕ) :
      (d,p) ∈ A ↔ d ≤ n ∧ 0 < p ∧ p ≤ d ∧ Feasible n K d p := by
    simp only [A,mem_filter,mem_product,mem_Icc]
    constructor
    · rintro ⟨⟨⟨_,h1⟩,⟨h2,_⟩⟩,h3,h4⟩
      exact ⟨h1,h2,h3,h4⟩
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨⟨⟨h2.trans_le h3,h1⟩,⟨h2,h3.trans h1⟩⟩,h3,h4⟩
  obtain ⟨e,h₀,he,h⟩ := (mass_threshold hn K).mpr hk
  obtain ⟨u,v,hu,hv,hvu,hf,_⟩ := (frontier hn K h₀ he).mp h
  obtain ⟨⟨d,p⟩,hm,hr⟩ := exists_min_image A (fun t => radius n t.1 t.2)
    ⟨(u,v),(mem _ _).mpr ⟨hu,hv,hvu,hf⟩⟩
  obtain ⟨hnd,hp,hpd,hF⟩ := (mem d p).mp hm
  refine ⟨d,p,hnd,hp,hpd,hF,fun ε h₀' he' => ?_⟩
  rw [frontier hn K h₀' he']
  constructor
  · rintro ⟨d',p',hd',hp',he'',hf',hr'⟩
    exact le_trans (hr (d',p') ((mem _ _).mpr ⟨hd',hp',he'',hf'⟩)) hr'
  · exact fun he'' => ⟨d,p,hnd,hp,hpd,hF,he''⟩

theorem solution : ScanFareyTarget := by
  intro n _ hn
  exact ⟨fun _ _ hp hpd => ⟨exact_grid hn hp hpd,one_fall hn hp hpd⟩,
    fun K _ h₀ he => frontier hn K h₀ he,optimum hn⟩

end ScanFarey
