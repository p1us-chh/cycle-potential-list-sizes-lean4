module

public import PoreReleaseFollowup1.Target
public import PoreRelease.Proof
import Mathlib.Tactic

@[expose] public section

namespace PoreReleaseFollowup1
open PoreRelease Finset
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n]

lemma capacity_mass (x : Load n) : mass (capacity x) = (units x : ℚ) := by
  simp [capacity, mass, units]

omit [NeZero n] in
lemma capacity_nonneg (x : Load n) (i : ZMod n) : 0 ≤ capacity x i := Nat.cast_nonneg _

omit [NeZero n] in
lemma block_capacity (x : Load n) (i : ZMod n) (l : ℕ) :
    block (capacity x) i l = (window x i l : ℚ) := by
  simp [block, capacity, window]

lemma block_sum (c : Vec n) (l : ℕ) :
    (∑ i, block c i l) = (l : ℚ) * mass c := by
  unfold block
  rw [sum_comm]
  simp_rw [sum_shift]
  simp [mass, nsmul_eq_mul]

lemma window_all (x : Load n) (i : ZMod n) : window x i n = units x := by
  have h : block (capacity x) i n = mass (capacity x) := by
    rw [block, ← sum_val (fun t => capacity x (i + (t : ZMod n)))]
    simp only [ZMod.natCast_zmod_val, mass]
    exact Equiv.sum_comp (Equiv.addLeft i) (capacity x)
  rw [block_capacity, capacity_mass] at h
  exact_mod_cast h

/-! ## Cyclic integer averaging -/

def residue (K : ℕ) (i : ZMod n) : ℕ := (i.val * K) % n

lemma residue_lt (K : ℕ) (i : ZMod n) : residue K i < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))

omit [NeZero n] in
lemma residue_repr (K l : ℕ) :
    residue K (l : ZMod n) = (l*K)%n := by
  rw [residue, ZMod.val_natCast, Nat.mod_mul_mod]

lemma mechanical_step (K : ℕ) (i : ZMod n) :
    n * mechanical n K i + residue K (i+1) = K + residue K i := by
  have eu := Nat.mod_add_div (i.val*K) n
  have ev := Nat.mod_add_div ((i.val+1)*K) n
  have hq : i.val*K/n ≤ (i.val+1)*K/n := Nat.div_le_div_right (Nat.mul_le_mul_right K (Nat.le_succ i.val))
  have hu : n * (i.val*K/n) ≤ n * ((i.val+1)*K/n) := Nat.mul_le_mul_left _ hq
  have hp : residue K (i+1) = ((i.val+1)*K)%n := by
    simpa using (residue_repr (n := n) K (i.val+1))
  rw [hp, mechanical, residue, Nat.mul_sub]
  have e : (i.val+1)*K = i.val*K+K := by ring
  omega

lemma mechanical_sum (K : ℕ) (i : ZMod n) (l : ℕ) :
    n * window (mechanical n K) i l + residue K (i + (l : ZMod n)) =
      l*K + residue K i := by
  induction l with
  | zero => simp [window]
  | succ l ih =>
    have h := mechanical_step K (i + (l : ZMod n))
    unfold window at ih ⊢
    rw [sum_range_succ, Nat.mul_add, Nat.cast_succ, ← add_assoc, Nat.succ_mul]
    omega

lemma mechanical_total (n K : ℕ) [NeZero n] : units (mechanical n K) = K := by
  have e := mechanical_sum K (0 : ZMod n) n
  rw [window_all, ZMod.natCast_self, add_zero, Nat.add_right_cancel_iff] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne n)) e

lemma mechanical_balanced (n K : ℕ) [NeZero n] : Balanced (mechanical n K) K := by
  intro h i
  have e := mechanical_sum K i h.val
  have h0 := residue_lt K i
  have h1 := residue_lt K (i + (h.val : ZMod n))
  have h2 := residue_lt K h
  unfold residue at h0 h1 h2 e
  have h3 := Nat.mod_add_div (h.val*K) n
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have lo : n * (h.val*K/n) ≤ n * window (mechanical n K) i h.val := by
    by_contra! hh
    have p : window (mechanical n K) i h.val + 1 ≤ h.val*K/n :=
      Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hn).mp hh)
    have q := Nat.mul_le_mul_left n p
    rw [Nat.mul_add, Nat.mul_one] at q
    omega
  have hi : n * window (mechanical n K) i h.val < n * (h.val*K/n + 2) := by
    rw [Nat.mul_add, Nat.mul_two]
    omega
  have hlow := (mul_le_mul_iff_right₀ hn).mp lo
  have := (Nat.mul_lt_mul_left hn).mp hi
  omega

lemma Rotation.balanced {x : Load n} {K : ℕ} (hr : Rotation x K) : Balanced x K := by
  obtain ⟨s,hs⟩ := hr
  intro h i
  have e : window x i h.val = window (mechanical n K) (i-s) h.val := by
    apply sum_congr rfl
    intro t _
    rw [← hs]
    congr 1
    abel
  rw [e]
  exact mechanical_balanced n K h (i-s)

/-- At a minimum of the slope, every forward block lies weakly below its mean.
Balance then makes the entire prefix sequence rigid. -/
lemma Balanced.rotation {x : Load n} {K : ℕ} (h : Balanced x K)
    (hn : 3 ≤ n) (hk : units x = K) : Rotation x K := by
  obtain ⟨s,_,hs⟩ := exists_min_image (univ : Finset (ZMod n))
    (slope (potential (capacity x))) univ_nonempty
  have he (l : ℕ) (hl : l ≤ n) : window x s l = l*K/n := by
    rcases hl.eq_or_lt with hln | hln
    · subst l
      rw [window_all, hk, Nat.mul_div_cancel_left K (by omega)]
    have ht := block_telescope hn (capacity x) s l
    rw [block_capacity, capacity_mass, hk] at ht
    have hx : (window x s l : ℚ) ≤ (l : ℚ)*K/n :=
      sub_nonpos.mp (ht.le.trans (sub_nonpos.mpr (hs _ (mem_univ _))))
    have hu : window x s l ≤ l*K/n := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact_mod_cast (le_div_iff₀ (size_pos n)).mp hx
    have hbal := h (l : ZMod n) s
    rw [ZMod.val_natCast_of_lt hln] at hbal
    omega
  refine ⟨s, fun i => ?_⟩
  have ha := he i.val (ZMod.val_lt i).le
  have hb := he (i.val+1) (ZMod.val_lt i)
  unfold window at ha hb
  rw [sum_range_succ, ha, ZMod.natCast_zmod_val] at hb
  unfold mechanical
  omega

lemma balanced_iff (hn : 3 ≤ n) {x : Load n} {K : ℕ} (hk : units x = K) :
    Balanced x K ↔ Rotation x K :=
  ⟨fun h => h.rotation hn hk, Rotation.balanced⟩

/-! ## Exact discrete variance defect -/

lemma integer_quadratic (u q : ℕ) :
    (0 : ℚ) ≤ ((u : ℚ)-q)*((u : ℚ)-q-1) := by
  rcases le_or_gt u q with h | h
  · have h' : (u : ℚ) ≤ q := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (q : ℚ)+1 ≤ u := by exact_mod_cast Nat.succ_le_of_lt h
    exact mul_nonneg (by linarith) (by linarith)

lemma integer_zero (u q : ℕ) :
    ((u : ℚ)-q)*((u : ℚ)-q-1) = 0 ↔ u = q ∨ u = q+1 := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_iff_eq_add', Nat.cast_inj]
  norm_cast

lemma defect_nonneg (x : Load n) (K : ℕ) (h : ZMod n) : 0 ≤ defect x K h :=
  sum_nonneg (fun _ _ => integer_quadratic _ _)

lemma defect_zero_iff (x : Load n) (K : ℕ) (h : ZMod n) :
    defect x K h = 0 ↔ ∀ i, window x i h.val = h.val*K/n ∨
      window x i h.val = h.val*K/n + 1 := by
  unfold defect
  dsimp only
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => integer_quadratic _ _)]
  simp only [mem_univ, forall_const, integer_zero]

lemma block_total (x : Load n) (K : ℕ) (hk : units x = K) (l : ℕ) :
    (∑ i, (window x i l : ℚ)) = (l : ℚ) * K := by
  simp_rw [← block_capacity]
  rw [block_sum, capacity_mass, hk]

lemma spread_decomposition {x : Load n} {K : ℕ} (hk : units x = K) (h : ZMod n) :
    spread (capacity x) h = remainderCost K h + defect x K h := by
  let q : ℚ := ↑(h.val*K/n)
  let s : ℚ := ↑(h.val*K%n)
  let a : Vec n := fun i => (window x i h.val : ℚ) - q
  have he : s + n * q = (h.val : ℚ)*K := by
    unfold q s
    exact_mod_cast Nat.mod_add_div (h.val*K) n
  have ha : ∑ i, a i = s := by
    unfold a
    rw [sum_sub_distrib, sum_const_site, block_total x K hk h.val]
    linarith only [he]
  have ht (i : ZMod n) : block (capacity x) i h.val - h.val * mass (capacity x) / n =
      a i - s/n := by
    rw [block_capacity, capacity_mass, hk, ← he]
    unfold a
    field_simp [size_ne n]
    ring
  have hd : defect x K h = ∑ i, a i * (a i - 1) := rfl
  rw [spread, hd, ← sub_eq_iff_eq_add, ← sum_sub_distrib]
  calc
    _ = ∑ i, ((1 - 2*s/n)*a i + (s/n)^2) := by
      apply sum_congr rfl
      intro i _
      rw [ht]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ha, sum_const_site]
      change (1 - 2*s/n)*s + n*(s/n)^2 = s * ((n : ℚ)-s)/n
      field_simp [size_ne n]
      ring

lemma weight_nonneg {r : ℚ} (hr : 0 ≤ r) (h : ZMod n) : 0 ≤ weight r h := by
  have h1 : (h.val : ℚ) < n := by exact_mod_cast ZMod.val_lt h
  unfold weight arc
  have := sub_nonneg.mpr h1.le
  positivity

lemma weight_pos {r : ℚ} (hr : 0 ≤ r) (h : ZMod n) (hh : h ≠ 0) : 0 < weight r h := by
  have h1 : (h.val : ℚ) < n := by exact_mod_cast ZMod.val_lt h
  have h2 : (0 : ℚ) < h.val := by
    exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero h).mp hh)
  unfold weight arc
  have := sub_pos.mpr h1
  positivity

lemma weighted_defect_zero {r : ℚ} (hr : 0 ≤ r) (x : Load n) (K : ℕ) :
    (∑ h, weight r h * defect x K h) = 0 ↔ Balanced x K := by
  rw [sum_eq_zero_iff_of_nonneg (fun h _ => mul_nonneg (weight_nonneg hr h) (defect_nonneg x K h))]
  constructor
  · intro e h
    by_cases h0 : h = 0
    · subst h
      simp [window]
    · have hd := (mul_eq_zero.mp (e h (mem_univ _))).resolve_left (weight_pos hr h h0).ne'
      exact (defect_zero_iff x K h).mp hd
  · intro h i _
    rw [(defect_zero_iff x K i).mpr (h i), mul_zero]

lemma variance_gap (hn : 3 ≤ n) {x : Load n} {K : ℕ} (hk : units x = K)
    {κ b r : ℚ} (hb : 0 < b) {X : Moments n} (hx : Solves (capacity x) κ b r X) :
    variance X - minimumVariance n K κ b r =
      (κ/n)^2 * ∑ h, weight r h * defect x K h := by
  rw [hx.variance_eq hn hb, capacity_mass, hk, heterogeneity, minimumVariance]
  simp_rw [spread_decomposition hk, mul_add]
  rw [sum_add_distrib]
  ring

lemma minimum_iff (hn : 3 ≤ n) {x : Load n} {K : ℕ} (hk : units x = K)
    {κ b r : ℚ} (hκ : 0 < κ) (hb : 0 < b) (hr : 0 ≤ r)
    {X : Moments n} (hx : Solves (capacity x) κ b r X) :
    variance X = minimumVariance n K κ b r ↔ Balanced x K := by
  have hp : 0 < (κ / (n : ℚ))^2 := pow_pos (div_pos hκ (size_pos n)) _
  rw [← sub_eq_zero, variance_gap hn hk hb hx, mul_eq_zero, or_iff_right hp.ne',
    weighted_defect_zero hr]

theorem solution : PoreReleaseFollowup1Target := by
  intro n _ hn K κ b r hκ hb hr
  constructor
  · have he := fields_solve hn (capacity (mechanical n K)) κ b r hb
    exact ⟨mechanical_total n K, _, he, (minimum_iff hn (mechanical_total n K) hκ hb hr he).mpr
      (mechanical_balanced n K)⟩
  intro x hk X hx
  refine ⟨variance_gap hn hk hb hx, ?_, minimum_iff hn hk hκ hb hr hx, balanced_iff hn hk⟩
  apply sub_nonneg.mp
  rw [variance_gap hn hk hb hx]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun h _ =>
    mul_nonneg (weight_nonneg hr h) (defect_nonneg x K h))

end PoreReleaseFollowup1
