module

public import OutletDesign.Target
import Mathlib.Tactic

@[expose] public section

namespace OutletDesign
open Finset

variable {V : Type} [Fintype V] {c : Weights V} {s : Finset V}
  {π ρ x t z : Vec V} {K ε : ℚ}

lemma lap_add (c : Weights V) (u v : Vec V) (i : V) :
    lap c (fun j => u j + v j) i = lap c u i + lap c v i := by
  unfold lap
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma lap_sub (c : Weights V) (u v : Vec V) (i : V) :
    lap c (fun j => u j - v j) i = lap c u i - lap c v i := by
  unfold lap
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma lap_total (hc : Network c) (u : Vec V) : ∑ i, lap c u i = 0 := by
  unfold lap
  have h : (∑ i, ∑ j, c i j * (u i - u j)) = -(∑ i, ∑ j, c i j * (u i - u j)) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hc.2.1 j i]
    ring
  linarith

lemma adjoint (hc : Network c) (u v : Vec V) :
    pair u (lap c v) = pair v (lap c u) := by
  have h : (∑ i, ∑ j, c i j * u i * v j) = ∑ i, ∑ j, c i j * v i * u j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hc.2.1 j i]
    ring
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr h.symm]
  unfold pair lap
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- A negative minimum off the boundary would have a strictly lower neighbour. -/
lemma minimum_principle (hc : Network c) (hs : s.Nonempty)
    (u : Vec V) (hS : ∀ i ∈ s, u i = 0) (hi : ∀ i ∉ s, 0 ≤ lap c u i) :
    ∀ i, 0 ≤ u i := by
  classical
  intro i
  by_contra! hu
  obtain ⟨m, _, hm⟩ := exists_min_image (univ : Finset V) u ⟨i,mem_univ _⟩
  have hn : u m < 0 := lt_of_le_of_lt (hm i (mem_univ _)) hu
  let B := univ.filter fun j => u j = u m
  have hB : ∀ j, j ∈ B ↔ u j = u m := fun j => by simp [B]
  have hdis (j) (hj : j ∈ B) : j ∉ s := by
    intro hj'
    exact hn.ne' ((hS j hj').symm.trans ((hB j).mp hj))
  have hproper : B ≠ univ := by
    obtain ⟨p,hp⟩ := hs
    intro he
    exact hdis p (he.symm ▸ mem_univ p) hp
  obtain ⟨a,ha,b,hb,hab⟩ := hc.2.2 B ⟨m,(hB m).mpr rfl⟩ hproper
  have ha' := (hB a).mp ha
  have hlt : u m < u b := lt_of_le_of_ne (hm b (mem_univ _))
    (fun he => hb ((hB b).mpr he.symm))
  have hx : lap c u a < 0 := by
    unfold lap
    apply sum_neg'
    · intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (hc.1 a j)
        (sub_nonpos.mpr (ha'.trans_le (hm j (mem_univ _))))
    · exact ⟨b,mem_univ _,mul_neg_of_pos_of_neg hab (sub_neg.mpr (ha'.trans_lt hlt))⟩
  exact hx.not_ge (hi a (hdis a ha))

lemma grounded_unique (hc : Network c) (hs : s.Nonempty)
    {u v : Vec V} (hu : Grounded c s π u) (hv : Grounded c s π v) : u = v := by
  have aux (x y : Vec V) (hx : Grounded c s π x) (hy : Grounded c s π y) :
      ∀ i, y i ≤ x i := by
    intro i
    apply sub_nonneg.mp
    exact minimum_principle hc hs (fun j => x j-y j)
      (fun j hj => by rw [hx.1 j hj,hy.1 j hj, sub_self])
      (fun j hj => by rw [lap_sub,hx.2 j hj,hy.2 j hj,sub_self]) i
  exact funext fun i => le_antisymm (aux v u hv hu i) (aux u v hu hv i)

lemma grounded_exists (hc : Network c) (hs : s.Nonempty) (π : Vec V) :
    ∃! t, Grounded c s π t := by
  classical
  let A : Vec V →ₗ[ℚ] Vec V :=
    { toFun := fun u i => if i ∈ s then u i else lap c u i
      map_add' := by
        intro u v
        ext i
        change (if i ∈ s then u i + v i else lap c (fun j => u j + v j) i) =
          (if i ∈ s then u i else lap c u i) + (if i ∈ s then v i else lap c v i)
        split <;> simp [lap_add]
      map_smul' := by
        intro a u
        ext i
        change (if i ∈ s then a*u i else lap c (fun j => a*u j) i) =
          a*(if i ∈ s then u i else lap c u i)
        split
        · rfl
        · unfold lap
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring }
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h (i : V) : (if i ∈ s then u i else lap c u i) = 0 := congrFun hu i
    apply grounded_unique (π := (0 : Vec V)) hc hs
    · exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
    · exact ⟨fun _ _ => rfl,fun i _ => by simp [lap]⟩
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp inj)
    (fun i => if i ∈ s then 0 else π i)
  have h (i : V) : (if i ∈ s then u i else lap c u i) =
      (if i ∈ s then 0 else π i) := congrFun hu i
  have hg : Grounded c s π u :=
    ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
  exact ⟨u,hg,fun _ hv => grounded_unique hc hs hv hg⟩

lemma source_exists (hc : Network c) (hs : s.Nonempty) (hr : Mass ρ 1)
    (hx : Mass x K) : ∃ z, Profile c ρ K x z := by
  classical
  obtain ⟨p,_⟩ := hs
  let f : Vec V := fun i => K * ρ i - x i
  obtain ⟨z,hz,_⟩ := grounded_exists hc (singleton_nonempty p) f
  refine ⟨z,hx,?_⟩
  have hf : ∑ i, f i = 0 := by
    unfold f
    rw [sum_sub_distrib,← mul_sum,hr.2,hx.2,mul_one,sub_self]
  have hh (i : V) (hi : i ≠ p) : lap c z i = f i := hz.2 i (by simpa using hi)
  have h : lap c z p - f p = 0 := by
    calc
      _ = ∑ i, (lap c z i - f i) := by
        symm
        exact sum_eq_single_of_mem p (mem_univ _)
          (fun i _ hi => sub_eq_zero.mpr (hh i hi))
      _ = 0 := by rw [sum_sub_distrib,lap_total hc,hf,sub_self]
  intro i
  by_cases hi : i=p
  · subst i
    exact sub_eq_zero.mp h
  exact hh i hi

lemma grounded_nonneg (hc : Network c) (hs : s.Nonempty)
    (hπ : Mass π 1) (ht : Grounded c s π t) : ∀ i, 0 ≤ t i :=
  minimum_principle hc hs t ht.1 fun i hi => (hπ.1 i).trans_eq (ht.2 i hi).symm

lemma sweep_off (ht : Grounded c s π t) (i) (hi : i ∉ s) : sweep c π t i = 0 :=
  sub_eq_zero.mpr (ht.2 i hi).symm

lemma sweep_mass (hc : Network c) (hs : s.Nonempty)
    (hπ : Mass π 1) (ht : Grounded c s π t) : Mass (sweep c π t) 1 := by
  constructor
  · have hn := grounded_nonneg hc hs hπ ht
    intro i
    by_cases hi : i ∈ s
    · apply sub_nonneg.mpr
      refine le_trans ?_ (hπ.1 i)
      exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc.1 i j)
        (sub_nonpos.mpr ((ht.1 i hi).trans_le (hn j)))
    · exact (sweep_off ht i hi).symm.le
  · unfold sweep
    rw [sum_sub_distrib,hπ.2,lap_total hc,sub_zero]

lemma pairing (hc : Network c) (t π u : Vec V) :
    pair π u = pair (sweep c π t) u + pair t (lap c u) := by
  rw [adjoint hc t u]
  unfold pair sweep
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma weighted_bound (hx : Mass x K) (u : Vec V) (a b : ℚ)
    (hl : ∀ i, x i ≠ 0 → a ≤ u i) (hh : ∀ i, x i ≠ 0 → u i ≤ b) :
    a*K ≤ pair x u ∧ pair x u ≤ b*K := by
  rw [← hx.2,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    by_cases hi : x i = 0
    · simp [hi]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hl i hi) (hx.1 i)
  · refine sum_le_sum fun i _ => ?_
    by_cases hi : x i = 0
    · simp [hi]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hh i hi) (hx.1 i)

lemma estimate (hc : Network c) (hs : s.Nonempty) (hπ : Mass π 1)
    (ht : Grounded c s π t) {p : V} (hp : ∀ i, t i ≤ t p) :
    Guarantees c s ρ π K ε (ε + K * t p / 2) (center c ρ π t K (t p)) := by
  let w := sweep c π t
  have supp (i) (hi : w i ≠ 0) : i ∈ s :=
    Classical.byContradiction fun h => hi (sweep_off ht i h)
  constructor
  · intro d e he
    suffices pair w d = pair w e by unfold center; rw [show sweep c π t = w from rfl,this]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    rw [he i (supp i hi)]
  intro x z d hz hd
  have hdiff : pair w d - pair w z = pair w (fun i => d i-z i) := by
    unfold pair
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hw : Mass w 1 := sweep_mass hc hs hπ ht
  have herror := weighted_bound hw (fun i => d i-z i) (-ε) ε
    (fun i hi => (abs_le.mp (hd i (supp i hi))).1)
    (fun i hi => (abs_le.mp (hd i (supp i hi))).2)
  rw [← hdiff, mul_one, mul_one] at herror
  have hx := weighted_bound hz.1 t 0 (t p)
    (fun i _ => grounded_nonneg hc hs hπ ht i) (fun i _ => hp i)
  have hpair : pair t (lap c z) = K * pair ρ t - pair x t := by
    unfold pair
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hz.2 i]
    ring
  have hi : pair π z = pair w z + (K * pair ρ t - pair x t) :=
    (pairing hc t π z).trans (by rw [hpair])
  change |pair w d + K * (pair ρ t - t p/2) - pair π z| ≤ _
  rw [hi,abs_le]
  constructor <;> linarith

variable [DecidableEq V]

def atom (p : V) : Vec V := fun i => if i = p then 1 else 0

lemma atom_mass (p : V) : Mass (atom p) 1 := by
  constructor
  · intro i
    unfold atom
    split <;> norm_num
  · simp [atom]

lemma weighted_atom (p : V) (u : Vec V) : pair u (atom p) = u p := by
  simp [pair,atom]

omit [DecidableEq V] in
lemma scale_mass (hx : Mass x 1) (hK : 0 ≤ K) : Mass (fun i => K * x i) K :=
  ⟨fun i => mul_nonneg hK (hx.1 i),by rw [← mul_sum,hx.2,mul_one]⟩

lemma reciprocity (hc : Network c) (ht : Grounded c s π t)
    {p : V} {G : Vec V} (hG : Grounded c s (atom p) G) : pair π G = t p := by
  calc
    pair π G = pair G (lap c t) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp [hG.1 i hi]
      rw [ht.2 i hi,mul_comm]
    _ = pair t (lap c G) := adjoint hc _ _
    _ = pair t (atom p) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp [ht.1 i hi]
      rw [hG.2 i hi]
    _ = t p := weighted_atom p t

lemma worst_pair (hc : Network c) (hs : s.Nonempty)
    (hr : Mass ρ 1) (hπ : Mass π 1) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (ht : Grounded c s π t) (p : V) :
    ∃ x y z v d, Profile c ρ K x z ∧ Profile c ρ K y v ∧
      Observes s ε z d ∧ Observes s ε v d ∧ pair π v - pair π z = 2 * ε + K * t p := by
  obtain ⟨G,hG,_⟩ := grounded_exists hc hs (atom p)
  let x := fun i => K * atom p i
  let y := fun i => K * sweep c (atom p) G i
  obtain ⟨z,hz⟩ := source_exists hc hs hr (scale_mass (atom_mass p) hK)
  let v := fun i => z i + K*G i + 2*ε
  let d := fun i => z i + ε
  refine ⟨x,y,z,v,d,hz,⟨scale_mass (sweep_mass hc hs (atom_mass p) hG) hK,?_⟩,?_,?_,?_⟩
  · intro i
    have hv : lap c v i = lap c z i + K * lap c G i := by
      unfold lap v
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [hv,hz.2]
    unfold y sweep
    ring
  · intro i _
    simp [d,abs_of_nonneg he]
  · intro i hi
    change |z i + ε - (z i + K*G i + 2*ε)| ≤ ε
    rw [hG.1 i hi,show z i+ε-(z i+K*0+2*ε) = -ε by ring,abs_neg,abs_of_nonneg he]
  · calc
      pair π v - pair π z = 2*ε*(∑ i, π i) + K * pair π G := by
        unfold pair v
        rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hπ.2, mul_one, reciprocity hc ht hG]

omit [DecidableEq V] in
lemma characterize (hc : Network c) (hs : s.Nonempty)
    (hr : Mass ρ 1) (hπ : Mass π 1) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (ht : Grounded c s π t) {p : V} (hp : ∀ i, t i ≤ t p) (R : ℚ) :
    (∃ A, Guarantees c s ρ π K ε R A) ↔ ε + K * t p / 2 ≤ R := by
  classical
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨x,y,z,v,d,hx,hy,hz,hv,h⟩ := worst_pair hc hs hr hπ hK he ht p
    linarith [(abs_le.mp (hA.2 x z d hx hz)).2,(abs_le.mp (hA.2 y v d hy hv)).1]
  · intro hR
    have h := estimate (ρ := ρ) (K := K) (ε := ε) hc hs hπ ht hp
    exact ⟨_,h.1,fun a u d h₁ h₂ => (h.2 a u d h₁ h₂).trans hR⟩

theorem solution : OutletDesignTarget := by
  classical
  intro V _ c s ρ π K ε hc hs hr hπ hK he
  refine ⟨fun _ hx => source_exists hc hs hr hx,grounded_exists hc hs π,?_⟩
  intro t ht
  refine ⟨grounded_nonneg hc hs hπ ht,sweep_mass hc hs hπ ht,sweep_off ht,?_⟩
  intro p hp
  exact ⟨estimate hc hs hπ ht hp,worst_pair hc hs hr hπ hK he ht p,
    characterize hc hs hr hπ hK he ht hp⟩

end OutletDesign
