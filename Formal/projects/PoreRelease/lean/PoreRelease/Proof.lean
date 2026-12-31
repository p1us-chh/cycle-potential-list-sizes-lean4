module

public import PoreRelease.Target
import Mathlib.Tactic

@[expose] public section

namespace PoreRelease
open Finset
set_option maxHeartbeats 1200000

variable {n : ℕ} [NeZero n]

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

lemma sum_val (f : ℕ → ℚ) :
    (∑ i : ZMod n, f i.val) = ∑ l ∈ range n, f l := by
  apply sum_nbij' ZMod.val (fun l => (l : ZMod n))
  · intro x _
    exact mem_range.mpr (ZMod.val_lt x)
  · intros
    exact mem_univ _
  · exact fun i _ => ZMod.natCast_zmod_val i
  · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
  · intros
    rfl

/-! ## The periodic Green kernel -/

omit [NeZero n] in
lemma arc_zero : arc (0 : ZMod n) = 0 := by simp [arc]

lemma arc_neg (h : ZMod n) : arc (-h) = arc h := by
  by_cases h0 : h = 0
  · simp [h0]
  unfold arc
  rw [ZMod.neg_val, ite_eq_right h0, Nat.cast_sub (ZMod.val_lt h).le]
  ring

lemma weight_symm (r : ℚ) (i j : ZMod n) : weight r (i-j) = weight r (j-i) := by
  rw [← neg_sub, weight, arc_neg, weight]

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

lemma lap_weight (hn : 3 ≤ n) (r : ℚ) (i j : ZMod n) :
    lap (fun x => weight r (x-j)) i = 1 - if i = j then (n : ℚ) else 0 := by
  have eq := lap_arc hn (i-j)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  simp only [lap, weight, show i+1-j = i-j+1 by abel, show i-1-j = i-j-1 by abel]
  ring

private lemma arc_sums_aux (N : ℚ) (m : ℕ) :
    (∑ x ∈ range m, (x : ℚ)*(N-x)/2) =
      N*m*(m-1)/4 - (m : ℚ)*(m-1)*(2*m-1)/12 ∧
    (∑ x ∈ range m, ((x : ℚ)*(N-x)/2)^2) =
      N^2*m*(m-1)*(2*m-1)/24 - N*m^2*(m-1)^2/8 +
      (m : ℚ)*(m-1)*(2*m-1)*(3*m^2-3*m-1)/120 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2]
    push_cast
    constructor <;> ring

lemma weight_sums (n : ℕ) [NeZero n] (r : ℚ) :
    (∑ h : ZMod n, weight r h) = n * delay n r ∧
    (∑ h : ZMod n, weight r h ^ 2) = n * (delay n r ^ 2 +
      (((n : ℚ)^2 - 1) * ((n : ℚ)^2 + 11) / 720)) := by
  have e := arc_sums_aux n n
  have e1 : (∑ i : ZMod n, arc i) = (n : ℚ)*((n : ℚ)^2-1)/12 := by
    unfold arc
    rw [sum_val (fun t => (t : ℚ)*((n : ℚ)-t)/2), e.1]
    ring
  have e2 : (∑ i : ZMod n, arc i ^ 2) = (n : ℚ)*((n : ℚ)^4-1)/120 := by
    unfold arc
    rw [sum_val (fun t => ((t : ℚ)*((n : ℚ)-t)/2)^2), e.2]
    ring
  simp only [weight, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const_site, e1, e2,
    delay]
  constructor <;> ring

/-! ## Summation by parts and a finite inverse with a movable outlet -/

def slope (v : Vec n) (i : ZMod n) : ℚ := v i - v (i-1)

omit [NeZero n] in
lemma lap_slope (v : Vec n) (i : ZMod n) : lap v i = slope v i - slope v (i+1) := by
  simp only [lap, slope, add_sub_cancel_right]
  ring

lemma sum_lap (v : Vec n) : ∑ i, lap v i = 0 := by
  simp_rw [lap_slope]
  rw [sum_sub_distrib, sum_shift, sub_self]

lemma by_parts (u v : Vec n) :
    (∑ i, u i * lap v i) = ∑ i, slope u i * slope v i := by
  have h : (∑ i, u i * slope v (i+1)) = ∑ i, u (i-1) * slope v i := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => ?_)
    change u i * slope v (i+1) = u (i+1-1) * slope v (i+1)
    rw [add_sub_cancel_right]
  simp_rw [lap_slope, mul_sub]
  rw [sum_sub_distrib, h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul]
  rfl

lemma lap_selfadjoint (u v : Vec n) :
    (∑ i, u i * lap v i) = ∑ i, v i * lap u i := by
  rw [by_parts, by_parts]
  exact sum_congr rfl fun i _ => mul_comm _ _

def convolution (r : ℚ) (f : Vec n) (j : ZMod n) : ℚ :=
  ∑ i, weight r (i-j) * f i

lemma kernel_action (hn : 3 ≤ n) (r : ℚ) (f : Vec n) (j : ZMod n) :
    (∑ i, f i * lap (fun x => weight r (x-j)) i) = mass f - n * f j := by
  simp_rw [lap_weight hn, mul_sub, mul_one, mul_ite, mul_zero]
  rw [sum_sub_distrib]
  simp [mass, mul_comm]

lemma convolution_lap (hn : 3 ≤ n) (r : ℚ) (f : Vec n) (j : ZMod n) :
    convolution r (lap f) j = mass f - n * f j := by
  unfold convolution
  rw [lap_selfadjoint (fun x => weight r (x-j)) f, kernel_action hn]

lemma lap_convolution (hn : 3 ≤ n) (r : ℚ) (f : Vec n) (j : ZMod n) :
    lap (convolution r f) j = mass f - n * f j := by
  rw [← kernel_action hn r f j]
  unfold lap convolution
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [weight_symm r i j, weight_symm r i (j+1), weight_symm r i (j-1)]
  have h1 := lap_weight hn r j i
  have h2 := lap_weight hn r i j
  unfold lap at h1 h2
  simp only [eq_comm (a := j) (b := i)] at h1
  rw [h2, ← h1]
  ring

lemma convolution_sum (r : ℚ) (f : Vec n) :
    (∑ j, convolution r f j) = n * delay n r * mass f := by
  unfold convolution mass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, sum_reflect, (weight_sums n r).1]

/-- The centered solution of the periodic Poisson equation. -/
def potential (f : Vec n) (j : ZMod n) : ℚ :=
  (delay n 0 * mass f - convolution 0 f j) / n

lemma potential_lap (hn : 3 ≤ n) (f : Vec n) (j : ZMod n) :
    lap (potential f) j = f j - mass f / n := by
  have h := lap_convolution hn 0 f j
  unfold lap at h
  unfold lap potential
  field_simp [size_ne n]
  linear_combination -h

lemma potential_sum (f : Vec n) : ∑ i, potential f i = 0 := by
  unfold potential
  rw [← sum_div, sum_sub_distrib, sum_const_site, convolution_sum]
  ring

lemma Outlet.poisson {r : ℚ} {j : ZMod n} {v f : Vec n} (h : Outlet r j v f) :
    v j = r * mass f ∧ ∀ i, lap v i = f i - if i=j then mass f else 0 := by
  have e : mass f = f j - lap v j := by
    calc
      mass f = ∑ i, (f i - lap v i) := by rw [sum_sub_distrib, sum_lap, sub_zero, mass]
      _ = f j - lap v j := by
        apply sum_eq_single j
        · intro i _ hij
          rw [h.2 i hij, sub_self]
        · simp
  refine ⟨h.1.trans (by rw [e]), fun i => ?_⟩
  by_cases hij : i = j
  · subst i
    simp [e]
  · simp [hij, h.2 i hij]

lemma outlet_of_poisson {r : ℚ} {j : ZMod n} {v f : Vec n}
    (h : v j = r * mass f)
    (he : ∀ i, lap v i = f i - if i=j then mass f else 0) :
    Outlet r j v f := by
  refine ⟨?_, fun i hi => ?_⟩
  · simp [he j, h]
  · simp [he i, hi]

lemma Outlet.integral {r : ℚ} {j : ZMod n} {v f : Vec n} (h : Outlet r j v f)
    (hn : 3 ≤ n) : mass v = convolution r f j := by
  have g := convolution_lap hn r v j
  unfold convolution at g ⊢
  simp_rw [h.poisson.2, mul_sub, mul_ite, mul_zero] at g
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ j), sub_self, weight,
    arc_zero, h.poisson.1] at g
  linear_combination -g

lemma Outlet.unique {r : ℚ} {j : ZMod n} {v u f : Vec n} (hv : Outlet r j v f)
    (hu : Outlet r j u f) (hn : 3 ≤ n) : v = u := by
  have he : lap v = lap u := funext fun i => (hv.poisson.2 i).trans (hu.poisson.2 i).symm
  funext i
  have h := convolution_lap hn 0 v i
  rw [he, convolution_lap hn, hv.integral hn, hu.integral hn] at h
  apply mul_left_cancel₀ (size_ne n)
  linarith only [h]

def solveOutlet (f : Vec n) (r : ℚ) (j i : ZMod n) : ℚ :=
  potential f i - potential f j + mass f / n * weight r (i-j)

lemma outlet_solution (hn : 3 ≤ n) (f : Vec n) (r : ℚ) (j : ZMod n) :
    Outlet r j (solveOutlet f r j) f := by
  apply outlet_of_poisson
  · simp only [solveOutlet, sub_self, weight, arc_zero]
    field_simp [size_ne n]
    ring
  intro i
  have hp := potential_lap hn f i
  have hw := lap_weight hn r i j
  unfold lap at hp hw
  unfold lap solveOutlet
  by_cases h : i=j
  · simp only [h, ite_true] at hp hw ⊢
    linear_combination (norm := (field_simp [size_ne n]; ring)) hp + mass f / (n : ℚ) * hw
  · simp only [ite_eq_right h] at hw ⊢
    linear_combination hp + mass f / (n : ℚ) * hw

/-! ## Elimination of the bound states -/

def source (c : Vec n) (κ : ℚ) (i : ZMod n) : ℚ := 1 + κ * c i

def source₂ (c : Vec n) (κ b : ℚ) (v : Vec n) (i : ZMod n) : ℚ :=
  2 * (source c κ i * v i + κ * c i / b)

def first (c : Vec n) (κ r : ℚ) (j i : ZMod n) : ℚ :=
  κ * (potential c i - potential c j) + retardation n (mass c) κ * weight r (i-j)

lemma mass_source (c : Vec n) (κ : ℚ) :
    mass (source c κ) = (n : ℚ) * retardation n (mass c) κ := by
  simp only [mass, source, sum_add_distrib, sum_const_site, ← mul_sum, retardation]
  field_simp [size_ne n]

lemma first_outlet (hn : 3 ≤ n) (c : Vec n) (κ r : ℚ) (j : ZMod n) :
    Outlet r j (first c κ r j) (source c κ) := by
  apply outlet_of_poisson
  · simp only [first, sub_self, weight, arc_zero, mass_source]
    ring
  intro i
  have hp := potential_lap hn c i
  have hw := lap_weight hn r i j
  rw [mass_source]
  unfold lap at hp hw
  unfold lap first source
  by_cases h : i=j
  · simp only [h, ite_true] at hp hw ⊢
    unfold retardation
    linear_combination κ * hp + (1 + κ * mass c / (n : ℚ)) * hw
  · simp only [ite_eq_right h] at hw ⊢
    unfold retardation
    linear_combination κ * hp + (1 + κ * mass c / (n : ℚ)) * hw

omit [NeZero n] in
lemma reduced (c : Vec n) (κ b r : ℚ) (X : Moments n) (hb : 0 < b) :
    Solves c κ b r X ↔ ∀ j,
      X.bound j = (fun i => X.mobile j i + 1/b) ∧
      Outlet r j (X.mobile j) (source c κ) ∧
      X.bound₂ j = (fun i => X.mobile₂ j i + 2 * X.bound j i / b) ∧
      Outlet r j (X.mobile₂ j) (source₂ c κ b (X.mobile j)) := by
  unfold Solves
  apply forall_congr'
  intro j
  have h1 : (∀ i, b * (X.bound j i - X.mobile j i) = 1) ↔
      X.bound j = (fun i => X.mobile j i + 1/b) := by
    rw [funext_iff]
    exact forall_congr' fun i => by
      field_simp
      constructor <;> intro h <;> linarith
  have h2 : (∀ i, b * (X.bound₂ j i - X.mobile₂ j i) = 2 * X.bound j i) ↔
      X.bound₂ j = (fun i => X.mobile₂ j i + 2 * X.bound j i / b) := by
    rw [funext_iff]
    exact forall_congr' fun i => by
      field_simp
      constructor <;> intro h <;> linarith
  rw [h1, h2]
  have merge (p : X.bound j = (fun i => X.mobile j i + 1/b))
      (q : X.bound₂ j = (fun i => X.mobile₂ j i + 2 * X.bound j i / b)) :
      (fun i => 1 + b * κ * c i * (X.bound j i - X.mobile j i)) = source c κ ∧
      (fun i => 2 * X.mobile j i + b * κ * c i * (X.bound₂ j i - X.mobile₂ j i)) =
        source₂ c κ b (X.mobile j) := by
    rw [q, p]
    constructor <;> funext i <;> simp only [source₂, source] <;> field_simp <;> ring
  constructor
  · rintro ⟨p,u,q,v⟩
    rw [(merge p q).1] at u
    rw [(merge p q).2] at v
    exact ⟨p,u,q,v⟩
  · rintro ⟨p,u,q,v⟩
    rw [(merge p q).1, (merge p q).2]
    exact ⟨p,u,q,v⟩

def fields (c : Vec n) (κ b r : ℚ) : Moments n :=
  let v := first c κ r
  let z := fun j i => v j i + 1/b
  let w := fun j => solveOutlet (source₂ c κ b (v j)) r j
  ⟨v, z, w, fun j i => w j i + 2 * z j i / b⟩

lemma fields_solve (hn : 3 ≤ n) (c : Vec n) (κ b r : ℚ) (hb : 0 < b) :
    Solves c κ b r (fields c κ b r) := by
  rw [reduced c κ b r _ hb]
  intro j
  exact ⟨rfl, first_outlet hn c κ r j, rfl, outlet_solution hn _ _ _⟩

lemma Solves.mobile_eq {c : Vec n} {κ b r : ℚ} {X : Moments n}
    (hx : Solves c κ b r X) (hn : 3 ≤ n) (hb : 0 < b) :
    X.mobile = first c κ r := by
  funext j
  exact (((reduced c κ b r X hb).mp hx j).2.1).unique (first_outlet hn c κ r j) hn

lemma Solves.fields_eq {c : Vec n} {κ b r : ℚ} {X : Moments n}
    (hx : Solves c κ b r X) (hn : 3 ≤ n) (hb : 0 < b) :
    X = fields c κ b r := by
  have hm := hx.mobile_eq hn hb
  have hr := (reduced c κ b r X hb).mp hx
  have hz : X.bound = fun j i => first c κ r j i + 1/b := by
    funext j
    rw [(hr j).1, hm]
  have hw : X.mobile₂ = fun j => solveOutlet (source₂ c κ b (first c κ r j)) r j := by
    funext j
    rw [← hm]
    exact (hr j).2.2.2.unique (outlet_solution hn _ _ _) hn
  have ht : X.bound₂ = fun j i => X.mobile₂ j i + 2 * X.bound j i / b :=
    funext fun j => (hr j).2.2.1
  cases X
  simp only at hm hz hw ht
  simp only [fields, ht, hz, hm, hw]

lemma Solves.reading_eq {c : Vec n} {κ b r : ℚ} {X : Moments n}
    (hx : Solves c κ b r X) (hn : 3 ≤ n) (hb : 0 < b) (j : ZMod n) :
    reading X j = convolution r (source c κ) j / n := by
  unfold reading
  rw [← (((reduced c κ b r X hb).mp hx j).2.1).integral hn, mass]

lemma Solves.mean_eq {c : Vec n} {κ b r : ℚ} {X : Moments n}
    (hx : Solves c κ b r X) (hn : 3 ≤ n) (hb : 0 < b) :
    mean X = predictedMean n (mass c) κ r := by
  have hf (j : ZMod n) : (∑ i, X.mobile j i) = convolution r (source c κ) j :=
    (((reduced c κ b r X hb).mp hx j).2.1).integral hn
  unfold mean predictedMean
  simp_rw [hf]
  rw [convolution_sum, mass_source]
  field_simp [size_ne n]

/-! ## A positive expansion in windows of every length -/

lemma block_telescope (hn : 3 ≤ n) (c : Vec n) (i : ZMod n) (l : ℕ) :
    block c i l - (l : ℚ) * mass c / n =
      slope (potential c) i - slope (potential c) (i + (l : ZMod n)) := by
  induction l with
  | zero => simp [block]
  | succ l ih =>
    have e := potential_lap hn c (i + (l : ZMod n))
    rw [lap_slope] at e
    unfold block at ih ⊢
    rw [sum_range_succ, Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linear_combination ih - e

def correlation (v : Vec n) (h : ZMod n) : ℚ := ∑ i, v i * v (i+h)

lemma lap_correlation (v : Vec n) (h : ZMod n) :
    lap (correlation v) h = ∑ i, slope v i * slope v (i+h) := by
  have b := by_parts v (fun i => v (i+h))
  unfold lap correlation
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  calc
    _ = ∑ i, v i * lap (fun x => v (x+h)) i := by
      apply sum_congr rfl
      intro i _
      simp only [lap, show i+1+h = i+(h+1) by abel, show i-1+h = i+(h-1) by abel]
      ring
    _ = _ := by
      rw [b]
      apply sum_congr rfl
      intro i _
      simp only [slope, show i-1+h = i+h-1 by abel]

lemma correlation_mass (v : Vec n) :
    mass (correlation v) = mass v ^ 2 := by
  unfold mass correlation
  rw [sum_comm, sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (v i * ·) (Equiv.sum_comp (Equiv.addLeft i) v)

lemma spread_slope (hn : 3 ≤ n) (c : Vec n) (h : ZMod n) :
    spread c h = 2 * (∑ i, potential c i * lap (potential c) i) -
      2 * lap (correlation (potential c)) h := by
  unfold spread
  rw [by_parts, lap_correlation]
  simp_rw [block_telescope hn, ZMod.natCast_zmod_val, sub_sq]
  have hs : (∑ i, slope (potential c) (i+h) ^ 2) = ∑ i, slope (potential c) i ^ 2 :=
    sum_shift (fun i => slope (potential c) i ^ 2) h
  rw [sum_add_distrib, sum_sub_distrib, hs]
  simp only [sq, mul_assoc, ← mul_sum]
  ring

lemma arc_action (hn : 3 ≤ n) (r : ℚ) (v : Vec n) :
    (∑ h, weight r h * lap v h) = mass v - n * v 0 := by
  simpa only [convolution, sub_zero] using convolution_lap hn r v 0

def work (c : Vec n) : ℚ := ∑ i, c i * potential c i

lemma potential_work (hn : 3 ≤ n) (c : Vec n) :
    (∑ i, potential c i * lap (potential c) i) = work c := by
  simp_rw [potential_lap hn, mul_sub]
  rw [sum_sub_distrib, ← sum_mul, potential_sum, zero_mul, sub_zero]
  exact sum_congr rfl (fun i _ => mul_comm _ _)

lemma total_spread (hn : 3 ≤ n) (c : Vec n) :
    (∑ h, spread c h) = 2 * n * work c := by
  simp_rw [spread_slope hn, potential_work hn]
  rw [sum_sub_distrib, sum_const_site, ← mul_sum, sum_lap]
  ring

lemma energy_formula (hn : 3 ≤ n) (c : Vec n) (r : ℚ) :
    heterogeneity c r =
      2 * n * (delay n r * work c + ∑ i, potential c i ^ 2) := by
  unfold heterogeneity
  simp_rw [spread_slope hn, potential_work hn, mul_sub]
  have h : (∑ i, weight r i * (2 * lap (correlation (potential c)) i)) =
      2 * ∑ i, weight r i * lap (correlation (potential c)) i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_sub_distrib, ← sum_mul, (weight_sums n r).1, h, arc_action hn,
    correlation_mass, show mass (potential c) = 0 from potential_sum c]
  simp only [correlation, add_zero, sq]
  ring

/-! ## Aggregating the second backward equation -/

lemma first_mass (c : Vec n) (κ r : ℚ) (j : ZMod n) :
    mass (first c κ r j) =
      n * (predictedMean n (mass c) κ r - κ * potential c j) := by
  change (∑ i, first c κ r j i) = _
  unfold first predictedMean
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, potential_sum,
    sum_const_site, sum_sub_site, (weight_sums n r).1]
  ring

lemma Solves.reading_potential {c : Vec n} {κ b r : ℚ} {X : Moments n}
    (hx : Solves c κ b r X) (hn : 3 ≤ n) (hb : 0 < b) (j : ZMod n) :
    reading X j = predictedMean n (mass c) κ r - κ * potential c j := by
  rw [reading, hx.mobile_eq hn hb]
  change mass (first c κ r j) / (n : ℚ) = _
  rw [first_mass, mul_div_cancel_left₀ _ (size_ne n)]

lemma potential_cross (hn : 3 ≤ n) (c : Vec n) (κ r : ℚ) :
    (∑ j, potential c j * convolution r (source c κ) j) =
      -(n : ℚ) * κ * ∑ j, potential c j ^ 2 := by
  have eq (j : ZMod n) := (first_outlet hn c κ r j).integral hn
  simp_rw [← eq, first_mass]
  calc
    _ = ∑ j, (n * predictedMean n (mass c) κ r * potential c j -
        n * κ * potential c j ^ 2) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, potential_sum]
      ring

lemma source_work (c : Vec n) (κ : ℚ) :
    mass (fun i => source c κ i * potential c i) = κ * work c := by
  unfold mass work source
  simp only [add_mul, one_mul, mul_assoc, sum_add_distrib, potential_sum, zero_add, mul_sum]

def squareConvolution (r : ℚ) (f : Vec n) (j : ZMod n) : ℚ :=
  ∑ i, weight r (i-j)^2 * f i

lemma square_sum (r : ℚ) (f : Vec n) :
    (∑ j, squareConvolution r f j) = n * (delay n r ^ 2 +
      (((n : ℚ)^2 - 1)*((n : ℚ)^2 + 11)/720)) * mass f := by
  unfold squareConvolution mass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, sum_reflect (fun h => weight r h ^ 2) i, (weight_sums n r).2]

lemma second_column (c : Vec n) (κ b r : ℚ) (j : ZMod n) :
    convolution r (source₂ c κ b (first c κ r j)) j =
      2 * (κ * convolution r (fun i => source c κ i * potential c i) j -
        κ * (potential c j * convolution r (source c κ) j) +
        retardation n (mass c) κ * squareConvolution r (source c κ) j +
        κ / b * convolution r c j) := by
  unfold convolution squareConvolution
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold source₂ first
  ring

lemma Solves.second_total {c : Vec n} {κ b r : ℚ} {X : Moments n}
    (hx : Solves c κ b r X) (hn : 3 ≤ n) (hb : 0 < b) :
    (∑ j, ∑ i, X.mobile₂ j i) =
      2 * (κ * (n * delay n r * (κ * work c)) -
        κ * (-(n : ℚ) * κ * ∑ j, potential c j ^ 2) +
        retardation n (mass c) κ *
          (n * (delay n r ^ 2 + (((n : ℚ)^2 - 1) * ((n : ℚ)^2 + 11) / 720)) *
            (n * retardation n (mass c) κ)) +
        κ / b * (n * delay n r * mass c)) := by
  have e (j : ZMod n) : (∑ i, X.mobile₂ j i) =
      convolution r (source₂ c κ b (first c κ r j)) j := by
    have h := ((reduced c κ b r X hb).mp hx j).2.2.2.integral hn
    rw [hx.mobile_eq hn hb] at h
    exact h
  simp_rw [e, second_column]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, ← mul_sum, convolution_sum, source_work, potential_cross hn,
    square_sum, mass_source, convolution_sum]

lemma Solves.variance_eq {c : Vec n} {κ b r : ℚ} {X : Moments n}
    (hx : Solves c κ b r X) (hn : 3 ≤ n) (hb : 0 < b) :
    variance X = baseline n (mass c) κ b r + (κ/n)^2 * heterogeneity c r := by
  rw [variance, hx.mean_eq hn hb, hx.second_total hn hb, energy_formula hn, baseline,
    predictedMean]
  field_simp [size_ne n]
  ring

theorem solution : PoreReleaseTarget := by
  intro n _ hn c κ b r _ _ hb _
  refine ⟨⟨fields c κ b r, fields_solve hn c κ b r hb, fun _ hx => hx.fields_eq hn hb⟩, ?_⟩
  intro X hx
  exact ⟨hx.reading_eq hn hb, hx.mean_eq hn hb, hx.variance_eq hn hb⟩

end PoreRelease
