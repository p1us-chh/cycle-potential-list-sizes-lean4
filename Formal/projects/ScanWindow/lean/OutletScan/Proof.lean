module

public import OutletScan.Target
import Mathlib.Tactic

@[expose] public section

namespace OutletScan
open Finset

set_option maxHeartbeats 1200000
variable {n K : ℕ} [NeZero n] {x y : Load n} {z : Vec n} {ε : ℚ}

def lap (u : Vec n) (i : ZMod n) := 2*u i - u (i+1) - u (i-1)

lemma size_pos (n : ℕ) [NeZero n] : 0 < (n : ℚ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

lemma size_ne (n : ℕ) [NeZero n] : (n : ℚ) ≠ 0 := (size_pos n).ne'

lemma sum_const_site (q : ℚ) : (∑ _i : ZMod n, q) = (n : ℚ) * q := by
  simp [ZMod.card, nsmul_eq_mul]

lemma sum_shift (v : Vec n) (h : ZMod n) : (∑ i, v (i + h)) = ∑ i, v i :=
  Equiv.sum_comp (Equiv.addRight h) v

lemma sum_sub_site (v : Vec n) (h : ZMod n) : (∑ i, v (i - h)) = ∑ i, v i :=
  (Equiv.subRight h).sum_comp v

lemma sum_reflect (v : Vec n) (h : ZMod n) : (∑ i, v (h - i)) = ∑ i, v i :=
  (Equiv.subLeft h).sum_comp v

omit [NeZero n] in
lemma arc_zero : arc (0 : ZMod n) = 0 := by simp [arc]

lemma arc_neg (h : ZMod n) : arc (-h) = arc h := by
  by_cases h0 : h = 0
  · simp [h0]
  unfold arc
  rw [ZMod.neg_val, ite_eq_right h0, Nat.cast_sub (ZMod.val_lt h).le]
  ring

omit [NeZero n] in
private lemma arc_nat {l : ℕ} (hl : l ≤ n) :
    arc (l : ZMod n) = (l : ℚ) * ((n : ℚ)-l) / 2 := by
  rcases hl.eq_or_lt with h | h
  · subst l
    simp [arc_zero]
  · rw [arc, ZMod.val_natCast_of_lt h]

lemma lap_arc (hn : 3 ≤ n) (x : ZMod n) :
    lap arc x = 1 - if x = 0 then (n : ℚ) else 0 := by
  unfold lap
  by_cases h : x = 0
  · have h1 : arc (1 : ZMod n) = ((n : ℚ)-1)/2 := by
      simpa using (arc_nat (n := n) (l := 1) (by omega))
    simp only [h, ite_true, zero_add, zero_sub, arc_neg, arc_zero, h1]
    ring
  have hx := ZMod.val_lt x
  have hx' : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero x).mp h)
  have eqp : x+1 = ((x.val+1 : ℕ) : ZMod n) := by simp
  have eqm : x-1 = ((x.val-1 : ℕ) : ZMod n) := by rw [Nat.cast_sub hx']; simp
  rw [ite_eq_right h, eqp, eqm, arc_nat (by omega), arc_nat (by omega), Nat.cast_add,
    Nat.cast_sub hx', Nat.cast_one, arc]
  ring

lemma scan_sum (x : Load n) :
    (∑ i, scan x i) = (units x : ℚ) * (∑ i : ZMod n, arc i) / n := by
  rw [units,Nat.cast_sum,sum_mul]
  unfold scan
  rw [← sum_div, sum_comm]
  simp only [← mul_sum, sum_reflect]

lemma scan_lap (hn : 3 ≤ n) (x : Load n) (i : ZMod n) :
    lap (scan x) i = (units x : ℚ) / n - (x i : ℚ) := by
  have hh (j : ZMod n) : 2 * arc (j-i) - arc (j-(i+1)) - arc (j-(i-1)) =
      1 - if j = i then (n : ℚ) else 0 := by
    have he := lap_arc hn (j-i)
    simp only [lap,sub_eq_zero] at he
    rw [show j-(i+1) = j-i-1 by abel, show j-(i-1) = j-i+1 by abel]
    linarith
  have ht : 2*(∑ j,(x j : ℚ)*arc (j-i)) - (∑ j,(x j : ℚ)*arc (j-(i+1))) -
      (∑ j,(x j : ℚ)*arc (j-(i-1))) =
      ∑ j, (x j : ℚ)*(1 - if j = i then (n : ℚ) else 0) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    linear_combination (x j : ℚ)*hh j
  simp [mul_sub,sum_sub_distrib] at ht
  rw [lap,scan,scan,scan,units,Nat.cast_sum]
  field_simp [size_ne n]
  linarith

/-! ## The fractional part of a first difference -/

lemma step_arc (hn : 3 ≤ n) (h : ZMod n) :
    arc (h-1) - arc h = ((n:ℚ)-1)/2 - (-h).val := by
  by_cases he : h = 0
  · have h1 : arc (1 : ZMod n) = ((n : ℚ)-1)/2 := by
      simpa using (arc_nat (n := n) (l := 1) (by omega))
    simp [he, arc_neg, arc_zero, h1]
  have ht := h.val_lt
  have hv : 1 ≤ h.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero h).mp he)
  have hm : h-1 = ((h.val-1 : ℕ) : ZMod n) := by rw [Nat.cast_sub hv]; simp
  rw [hm, arc_nat (by omega), Nat.cast_sub hv, Nat.cast_one,
    ZMod.neg_val, ite_eq_right he, Nat.cast_sub ht.le, arc]
  ring

def residueMass (x : Load n) (i : ZMod n) : ℕ := ∑ a, x a * (i-a).val

lemma step_formula (hn : 3 ≤ n) (x : Load n) (i : ZMod n) :
    scan x (i+1) - scan x i =
      ((units x : ℚ) * ((n:ℚ)-1)/2 - residueMass x i) / n := by
  rw [scan,scan,← sub_div, ← sum_sub_distrib, units, residueMass, Nat.cast_sum, Nat.cast_sum]
  congr 1
  rw [sum_mul, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [Nat.cast_mul,← mul_sub,show a-(i+1)=a-i-1 by abel,step_arc hn,neg_sub]
  ring

lemma phase_int (x : Load n) (i : ZMod n) :
    ∃ k : ℤ, (units x : ℚ)*i.val - (label x).val - residueMass x i = (n:ℚ)*k := by
  let w : ℤ := (units x : ℤ)*i.val - (label x).val - residueMass x i
  have hh : (w : ZMod n) = 0 := by
    simp only [w,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    simp only [units,ZMod.natCast_zmod_val, residueMass, Nat.cast_sum, Nat.cast_mul, label, mul_sub, sum_sub_distrib, sum_mul]
    ring
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w n).mp hh
  refine ⟨k,?_⟩
  unfold w at hk
  exact_mod_cast hk

lemma step_base (hn : 3 ≤ n) (x : Load n) (i : ZMod n) :
    ∃ k : ℤ, scan x (i+1)-scan x i = base (units x) (label x) i + k := by
  obtain ⟨k,hk⟩ := phase_int x i
  refine ⟨k,?_⟩
  rw [step_formula hn, base]
  field_simp [size_ne n]
  linarith

lemma lifted_ok (hn : 3 ≤ n) (he : ε < 1/4) (hf : Fits x z ε) (i : ZMod n) :
    lifted (units x) z (label x) i = scan x (i+1) - scan x i := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨k,hk⟩ := step_base hn x i
  have h₁ := abs_le.mp (hc (i+1))
  have h₂ := abs_le.mp (hc i)
  have hround : ⌊z (i+1)-z i-base (units x) (label x) i+1/2⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [lifted,hround,hk]

lemma reconstruct (hn : 3 ≤ n) (he : ε < 1/4) (hf : Fits x z ε) :
    guess (units x) z (label x) = x := by
  funext i
  rw [guess,lifted_ok hn he hf,lifted_ok hn he hf, sub_add_cancel]
  have hh := scan_lap hn x i
  unfold lap at hh
  rw [show (units x : ℚ)/n + (scan x (i+1)-scan x i) - (scan x i-scan x (i-1)) =
    (x i : ℚ) by linarith,Int.floor_natCast, Int.toNat_natCast]

lemma fits_iff (x : Load n) (z : Vec n) (ε : ℚ) :
    Fits x z ε ↔ ∀ i j, (scan x i - z i) - (scan x j - z j) ≤ 2*ε := by
  constructor
  · rintro ⟨c,hc⟩ i j
    linarith [(abs_le.mp (hc i)).2,(abs_le.mp (hc j)).1]
  · intro h
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => scan x i-z i) univ_nonempty
    refine ⟨ε-(scan x i-z i),fun j => ?_⟩
    rw [abs_le]
    have hh : scan x j-z j ≤ scan x i-z i := hi j (mem_univ j)
    constructor <;> linarith [h i j]

lemma mem_recover (hn : 3 ≤ n) (he : ε < 1/4) (x : Load n) (K : ℕ) :
    x ∈ recover K z ε ↔ units x = K ∧ Fits x z ε := by
  rw [recover,mem_filter,← fits_iff]
  refine ⟨And.right,fun hh => ⟨?_,hh⟩⟩
  apply mem_image.mpr
  exact ⟨label x,mem_univ _,by rw [←hh.1]; exact reconstruct hn he hh.2⟩

lemma count (K : ℕ) (z : Vec n) (ε : ℚ) : (recover K z ε).card ≤ n := by
  unfold recover
  refine le_trans (card_filter_le _ _) (le_trans card_image_le ?_)
  simp [ZMod.card]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
lemma tight : (recover 5 five (1/5)).card = 5 := by
  decide +kernel

theorem solution : OutletScanTarget := by
  refine ⟨?_,tight⟩
  intro n K _ hn z ε _ he
  exact ⟨fun x hx hf => by rw [←hx]; exact reconstruct hn he hf,
    fun x => mem_recover hn he x K, count K z ε⟩

end OutletScan
