module

public import WindowRank.Target
import Mathlib.Tactic

@[expose] public section

namespace WindowRank
noncomputable section
open Finset Polynomial
set_option maxHeartbeats 900000

/- A local reflection with the usual squared length cleared.
The diagonal parameter will later be z times the square root of p-1. -/
section Local
variable {R : Type} [CommRing R] {p : ℕ}

def step (t : R) (s k : Fin p) := if k = s then t else 1

def column (t : R) (s b k : Fin p) :=
  (t^2+((p:R)-1))*(if k = b then 1 else 0) - 2 * step t s b * step t s k

def probe (t : R) (s k : Fin p) := (t+((p:R)-1))*(if k = s then 1 else 0) - 1

lemma sumstep (t : R) (s : Fin p) : ∑ k, step t s k = t+((p:R)-1) := by
  calc
    _ = ∑ k : Fin p, ((if k = s then t-1 else 0)+1) := by
      apply sum_congr rfl
      intro k _
      unfold step
      split <;> ring
    _ = _ := by rw [sum_add_distrib]; simp; ring

lemma normstep (t : R) (s : Fin p) : ∑ k, step t s k * step t s k = t^2+((p:R)-1) := by
  rw [← sumstep (t^2) s]
  apply sum_congr rfl
  intro k _
  unfold step
  split <;> ring

lemma columns_orthogonal (t : R) (s b b' : Fin p) (hne : b ≠ b') :
    ∑ k, column t s b k * column t s b' k = 0 := by
  let n := t^2+((p:R)-1)
  have aux (j : Fin p) (v : Fin p → R) :
      ∑ k, column t s j k * v k =
      n * v j - 2*step t s j * ∑ k, step t s k * v k := by
    simp only [column,sub_mul,mul_assoc, sum_sub_distrib,← mul_sum]
    simp [ite_mul, n]
  rw [aux]
  have hv : ∑ k, step t s k * column t s b' k = -(n*step t s b') := by
    simp_rw [mul_comm (step t s _) (column t s b' _)]
    rw [aux,normstep]
    unfold n
    ring
  rw [hv]
  simp only [column, ite_eq_right hne]
  unfold n
  ring

lemma probing (t : R) (i s b : Fin p) (hz : t^2+((p:R)-1) = 0) :
    ∑ k, probe t i k * column t s b k =
      (-2 * step t s b) * ((t+((p:R)-1)) * (step t s i-1)) := by
  have he (v : Fin p → R) :
      ∑ k, probe t i k * v k = (t+((p:R)-1))*v i - ∑ k, v k := by
    simp only [probe,sub_mul,one_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    simp [ite_mul]
  rw [he]
  simp only [column,hz,zero_mul,zero_sub, sum_neg_distrib,← mul_sum,sumstep]
  ring
end Local

def root (p : ℕ) := Real.sqrt ((p:ℝ)-1)

lemma root_pos {p} (hp : 2 ≤ p) : 0 < root p :=
  Real.sqrt_pos.mpr (by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith)

def tip (p : ℕ) : ℂ := Complex.I * root p

lemma tip_sq {p} (hp : 2 ≤ p) : tip p ^ 2 + ((p:ℂ)-1) = 0 := by
  have h₀ : 0 ≤ (p:ℝ)-1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  unfold tip root
  rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt h₀]
  push_cast
  ring

lemma local_nonzero {p} (hp : 2 ≤ p) (s b : Fin p) :
    ∑ k, probe (tip p) s k * column (tip p) s b k ≠ 0 := by
  have h := (root_pos hp).ne'
  have hi : (tip p).im ≠ 0 := by simpa [tip] using h
  have ht : tip p ≠ 0 := fun h' => hi (by rw [h']; rfl)
  have hw : step (tip p) s b ≠ 0 := by unfold step; split; exact ht; exact one_ne_zero
  have hv : tip p + ((p:ℂ)-1) ≠ 0 := by
    intro hz
    apply hi
    simpa using congrArg Complex.im hz
  have hd : tip p-1 ≠ 0 := by
    intro hz
    apply hi
    simpa using congrArg Complex.im hz
  rw [probing _ _ _ _ (tip_sq hp)]
  have he : step (tip p) s s = tip p := ite_eq_left rfl
  rw [he]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hw) (mul_ne_zero hv hd)

section Tensor
variable {J U : Type} [Fintype J] [DecidableEq J] [Fintype U]
variable (d : J → ℕ) (c : U → ℕ) (s b : U → (i : J) → Fin (d i))
abbrev Box {J : Type} (d : J → ℕ) := (i : J) → Fin (d i)

def vectors (z : ℝ) (u : U) (k : Box d) :=
  ∏ i, column (z * root (d i)) (s u i) (b u i) (k i)

def tests (z : ℝ) (u : U) (k : Box d) :=
  ∏ i, probe (z * root (d i)) (s u i) (k i)

omit [Fintype U] in
lemma crossing (hc : Cross d c s b) (z : ℝ) (u v : U) (h : c u ≠ c v) :
    ∑ k, vectors d s b z u k * vectors d s b z v k = 0 := by
  obtain ⟨i,hi,hn⟩ := hc u v h
  simp only [vectors,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j k =>
    column (z * root (d j)) (s u j) (b u j) k *
      column (z * root (d j)) (s v j) (b v j) k)]
  apply prod_eq_zero (mem_univ i)
  rw [hi]
  exact columns_orthogonal _ _ _ _ hn

def gramP : Matrix U U ℂ[X] := fun u v =>
  if c u = c v then
    ∏ i, ∑ k, probe (X * C (root (d i) : ℂ)) (s u i) k *
      column (X * C (root (d i) : ℂ)) (s v i) (b v i) k
  else 0

variable [DecidableEq U]

def atPoint (z : ℂ) := (evalRingHom z).mapMatrix (gramP d c s b)

omit [DecidableEq J] in
lemma point (z : ℂ) (u v : U) :
    atPoint d c s b z u v =
    if c u = c v then
      ∏ i, ∑ k, probe (z * (root (d i) : ℂ)) (s u i) k *
        column (z * (root (d i) : ℂ)) (s v i) (b v i) k
    else 0 := by
  change (evalRingHom z) (gramP d c s b u v) = _
  unfold gramP
  split
  · simp only [probe,column,step, map_prod,map_sum,map_mul,map_add,map_sub,map_pow,
      map_natCast,map_ofNat,apply_ite (evalRingHom z),map_zero,map_one]
    simp [Polynomial.coe_evalRingHom]
  · exact map_zero _

omit [DecidableEq J] in
lemma diagonal_test (hd : ∀ i, 2 ≤ d i)
    (hinj : Function.Injective (fun u => (c u,s u))) :
    (atPoint d c s b Complex.I).det ≠ 0 := by
  classical
  let A := atPoint d c s b Complex.I
  have hdiag : A = Matrix.diagonal (fun u => A u u) := by
    ext u v
    by_cases huv : u = v
    · subst v
      rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ huv]
    dsimp only [A]
    rw [point]
    split
    next h =>
      have hs : s u ≠ s v := by
        intro hs
        apply huv
        apply hinj
        exact Prod.ext h hs
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
      apply prod_eq_zero (mem_univ i)
      change ∑ k, probe (tip (d i)) (s u i) k * column (tip (d i)) (s v i) (b v i) k = 0
      rw [probing _ _ _ _ (tip_sq (hd i))]
      have hz : step (tip (d i)) (s v i) (s u i) = 1 := ite_eq_right hi
      rw [hz,sub_self,mul_zero,mul_zero]
    next => rfl
  change A.det ≠ 0
  rw [hdiag,Matrix.det_diagonal]
  apply prod_ne_zero_iff.mpr
  intro u _
  dsimp only [A]
  rw [point,ite_eq_left rfl]
  apply prod_ne_zero_iff.mpr
  intro i _
  exact local_nonzero (hd i) (s u i) (b u i)

omit [DecidableEq J] in
lemma ordinary_test (hd : ∀ i, 2 ≤ d i)
    (hinj : Function.Injective (fun u => (c u,s u))) :
    ∃ z : ℝ, (atPoint d c s b z).det ≠ 0 := by
  have hp : (gramP d c s b).det ≠ 0 := by
    intro h
    apply diagonal_test d c s b hd hinj
    rw [atPoint,← RingHom.map_det,h,map_zero]
  by_contra! h
  have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆
      {z | (gramP d c s b).det.IsRoot z} := by
    rintro _ ⟨z,rfl⟩
    specialize h z
    rw [atPoint,← RingHom.map_det] at h
    exact h
  exact (Set.infinite_range_of_injective Complex.ofReal_injective)
    ((Polynomial.finite_setOfPred_isRoot hp).subset hsub)

lemma real_form (z : ℝ) (u v : U) :
    atPoint d c s b z u v =
    if c u = c v then (↑(∑ k, tests d s z u k * vectors d s b z v k) : ℂ) else 0 := by
  rw [point]
  split
  · simp only [tests,vectors,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j k =>
      probe (z * root (d j)) (s u j) k * column (z * root (d j)) (s v j) (b v j) k)]
    simp [probe,column,step,apply_ite Complex.ofReal]
  · rfl
end Tensor
open Matrix

/- In the real specialization, any linear relation splits by colour.
Testing the part of one colour against the whole relation gives zero
squared length. -/
private lemma split_groups {U K : Type} [Fintype U] [Fintype K] (c : U → ℕ)
    (X : U → K → ℝ) (ort : ∀ u v, c u ≠ c v → ∑ k, X u k * X v k = 0)
    (a : U → ℝ) (ha : ∑ u, a u • X u = 0) (g : ℕ) (k : K) :
    ∑ u, (if g = c u then a u * X u k else 0) = 0 := by
  let H := fun k => ∑ u, if g = c u then a u * X u k else 0
  have h₀ (k : K) : ∑ u, a u * X u k = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun ha k
  have h₁ (v : U) (hv : g ≠ c v) : ∑ k, H k * X v k = 0 := by
    unfold H
    simp only [sum_mul, ite_mul,zero_mul,mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    by_cases hi : g = c i
    · simp only [ite_eq_left hi, ← mul_sum]
      rw [ort i v (by rw [← hi]; exact hv),mul_zero]
    · simp [hi]
  have h₂ : ∑ k, H k * H k = 0 := by
    calc
      _ = ∑ k, H k * (∑ u, a u * X u k) := by
        conv_lhs => arg 2; ext x; arg 2; unfold H
        simp only [mul_sum,mul_ite,mul_zero, mul_left_comm (H _)]
        rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun k u => a u * (H k * X u k))]
        apply sum_congr rfl
        intro v _
        by_cases hv : g = c v
        · simp [hv]
        · simp [hv,← mul_sum,h₁ v hv]
      _ = 0 := by simp [h₀]
  have h₃ := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (H i))).mp h₂ k (mem_univ _)
  exact (mul_eq_zero.mp h₃).elim id id

theorem solution : WindowRankTarget := by
  intro J U _ _ d hd c s b hinj hcross
  classical
  obtain ⟨z,hz⟩ := ordinary_test d c s b hd hinj
  have hi : LinearIndependent ℝ (vectors d s b z) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have group := split_groups c _ (crossing d c s b hcross z) a ha
    let A := atPoint d c s b (z:ℂ)
    have kill : A *ᵥ (fun v => (a v:ℂ)) = 0 := by
      ext u : 1
      change ∑ v, atPoint d c s b (z:ℂ) u v * (a v:ℂ) = 0
      have realzero : ∑ v, (if c u = c v then
          (∑ k, tests d s z u k * vectors d s b z v k) * a v else 0) = 0 := by
        calc
          _ = ∑ k, tests d s z u k * (∑ v, if c u = c v then a v * vectors d s b z v k else 0) := by
            simp only [mul_sum,mul_ite,mul_zero]
            rw [sum_comm (f := fun k v => if c u = c v then tests d s z u k *
              (a v * vectors d s b z v k) else 0)]
            apply sum_congr rfl
            intro v _
            by_cases h : c u = c v
            · simp only [ite_eq_left h,sum_mul]
              apply sum_congr rfl
              intro k _
              ring
            · simp [h]
          _ = 0 := by simp [group]
      rw [← Complex.ofReal_zero,← realzero,Complex.ofReal_sum]
      apply sum_congr rfl
      intro v _
      rw [real_form]
      split <;> simp
    have zero := Matrix.eq_zero_of_mulVec_eq_zero hz kill
    intro i
    exact Complex.ofReal_eq_zero.mp (congrFun zero i)
  have h := hi.fintype_card_le_finrank
  simpa only [Module.finrank_pi,Box,Fintype.card_pi,Fintype.card_fin] using h

end
end WindowRank
