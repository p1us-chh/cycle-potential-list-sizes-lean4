module

public import PoreReleaseFollowup3.Target
public import PoreReleaseFollowup1.Proof
import Mathlib.Tactic

@[expose] public section

namespace PoreReleaseFollowup3
open PoreRelease PoreReleaseFollowup1 Finset

set_option maxHeartbeats 1200000
variable {n K : ℕ} [NeZero n] {κ b r : ℚ}

lemma invert (hn : 3 ≤ n) (hb : 0 < b) {x : Load n} (hk : units x = K)
    {X : Moments n} (hx : Solves (capacity x) κ b r X) (i : ZMod n) :
    lap (reading X) i = κ * ((K : ℚ) / n - capacity x i) := by
  have h := potential_lap hn (capacity x) i
  rw [capacity_mass, hk] at h
  unfold lap at h ⊢
  simp only [hx.reading_potential hn hb]
  linear_combination -κ * h

def delta (x y : Load n) (i : ZMod n) : ℚ :=
  potential (capacity x) i - potential (capacity y) i

lemma delta_lap (hn : 3 ≤ n) {x y : Load n} (hx : units x = K) (hy : units y = K)
    (i : ZMod n) : lap (delta x y) i = (x i : ℚ) - y i := by
  have h := potential_lap hn (capacity x) i
  have g := potential_lap hn (capacity y) i
  rw [capacity_mass, hx] at h
  rw [capacity_mass, hy] at g
  unfold lap capacity at h g
  unfold lap delta capacity
  linear_combination h - g

lemma difference (hn : 3 ≤ n) (hb : 0 < b) {x y : Load n}
    (hx : units x = K) (hy : units y = K) {X Y : Moments n}
    (hX : Solves (capacity x) κ b r X) (hY : Solves (capacity y) κ b r Y) (i : ZMod n) :
    reading X i - reading Y i = -κ * delta x y i := by
  rw [hX.reading_potential hn hb, hY.reading_potential hn hb, capacity_mass, capacity_mass,
    hx, hy, delta]
  ring

/-! ## An integral Laplacian forces all increments of a fixed length to agree modulo one. -/

variable {x y : Load n} {f : Vec n}

lemma slope_int (h : ∀ i, lap f i = (x i : ℚ) - y i) (i j : ZMod n) :
    ∃ z : ℤ, slope f i - slope f j = z := by
  suffices aux : ∀ t : ℕ, ∃ z : ℤ, slope f (j+t) - slope f j = z by
    simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using aux (i-j).val
  intro t
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    have hg := h (j+k)
    rw [lap_slope] at hg
    refine ⟨z - x (j+k) + y (j+k), ?_⟩
    rw [Nat.cast_succ, ← add_assoc]
    push_cast
    linarith

lemma increments (h : ∀ i, lap f i = (x i : ℚ) - y i) (i j t : ZMod n) :
    ∃ z : ℤ, (f (i+t) - f i) - (f (j+t) - f j) = z := by
  suffices aux : ∀ l : ℕ, ∃ z : ℤ, (f (i+l) - f i) - (f (j+l) - f j) = z by
    simpa only [ZMod.natCast_zmod_val] using aux t.val
  intro l
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := slope_int h (i+k+1) (j+k+1)
    simp only [slope, add_sub_cancel_right] at hw
    refine ⟨z+w, ?_⟩
    rw [Int.cast_add, Nat.cast_succ, ← add_assoc, ← add_assoc]
    linarith

def periods (f : Vec n) : AddSubgroup (ZMod n) where
  carrier := {t | ∀ i, f (i+t) = f i}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    rw [← add_assoc, hb _, ha _]
  neg_mem' := by
    intro a ha i
    simpa using (ha (i + -a)).symm

lemma periods_iff (h : ∀ i, lap f i = (x i : ℚ) - y i)
    {u v : ZMod n} (hi : ∀ i, f i ≤ f u) (lo : ∀ i, f v ≤ f i)
    (hs : f u - f v < 1) (a t : ZMod n) :
    t ∈ periods f ↔ f (a+t) = f a := by
  refine ⟨fun ht => ht a, fun ha i => ?_⟩
  obtain ⟨z,hz⟩ := increments h i a t
  have hp : (-1 : ℤ) < z := by
    exact_mod_cast (show (-1 : ℚ) < (z : ℚ) by linarith [hi i, lo (i+t)])
  have hq : z < 1 := by
    exact_mod_cast (show (z : ℚ) < 1 by linarith [lo i, hi (i+t)])
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero] at hz
  linarith

lemma spectrum_bound (h : ∀ i, lap f i = (x i : ℚ) - y i)
    (hk : units x = K) (hne : x ≠ y)
    {u v : ZMod n} (hi : ∀ i, f i ≤ f u) (lo : ∀ i, f v ≤ f i)
    (hs : f u - f v < 1) :
    ∃ d : ℕ, Level n K d ∧ (n : ℚ) * (f u - f v) = n - d := by
  classical
  let P := periods f
  let d := Fintype.card P
  have hd : 0 < d := Fintype.card_pos
  have hdn : d ∣ n := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card] using P.card_addSubgroup_dvd_card
  have hsum : (∑ t : ZMod n, if t ∈ P then 1 else 0 : ℚ) = d := by
    rw [sum_boole, ← Fintype.card_subtype]
  have h1 : (1 : ZMod n) ∉ P := by
    intro he
    apply hne
    funext i
    have hp : f (i+1) = f i := he i
    have hm : f (i-1) = f i := by simpa using (he (i-1)).symm
    have hh := h i
    rw [lap, hp, hm] at hh
    exact_mod_cast (show (x i : ℚ) = y i by linarith)
  have htop : f (u+1) < f u :=
    lt_of_le_of_ne (hi _) (mt (periods_iff h hi lo hs u 1).mpr h1)
  have hdK : d ≤ K := by
    have hc : (∑ t : ZMod n, if t ∈ P then 1 else 0 : ℚ) ≤
        ∑ t : ZMod n, (x (u+t) : ℚ) := by
      apply sum_le_sum
      intro t _
      split_ifs with ht
      · have hu : f (u+t) = f u := ht u
        have hw : f (u+t+1) = f (u+1) := by rw [add_right_comm]; exact ht _
        have he := h (u+t)
        rw [lap, hu, hw] at he
        have hx : (0 : ℚ) < x (u+t) := by
          linarith [hi (u+t-1), Nat.cast_nonneg (α := ℚ) (y (u+t))]
        exact_mod_cast (show 1 ≤ x (u+t) from (show (0:ℕ) < x (u+t) by exact_mod_cast hx))
      · exact Nat.cast_nonneg _
    have hc' : (∑ t : ZMod n, (x (u+t) : ℚ)) = K := by
      change (∑ t, capacity x (u+t)) = K
      rw [show (∑ t, capacity x (u+t)) = ∑ t, capacity x t from
        Equiv.sum_comp (Equiv.addLeft u) (capacity x)]
      exact (capacity_mass x).trans (congrArg Nat.cast hk)
    rw [hsum, hc'] at hc
    exact_mod_cast hc
  have hr (t : ZMod n) :
      (f (v+t) - f v) - (f (u+t) - f u) = 1 - (if t ∈ P then 1 else 0 : ℚ) := by
    split_ifs with ht
    · rw [show f (v+t) = f v from ht v, show f (u+t) = f u from ht u]
      ring
    · have lt : f (u+t) < f u :=
        lt_of_le_of_ne (hi _) (mt (periods_iff h hi lo hs u t).mpr ht)
      obtain ⟨z,hz⟩ := increments h v u t
      have hp : (0 : ℤ) < z := by
        exact_mod_cast (show (0 : ℚ) < z by linarith [lo (v+t)])
      have hq : z < 2 := by
        exact_mod_cast (show (z : ℚ) < 2 by linarith [hi (v+t), lo (u+t)])
      rw [hz, show z = 1 by omega, Int.cast_one, sub_zero]
  have ht := sum_congr (s₁ := univ) rfl (fun t _ => hr t)
  have heq (a : ZMod n) : (∑ t, f (a+t)) = ∑ t, f t := Equiv.sum_comp (Equiv.addLeft a) f
  simp only [sum_sub_distrib, sum_const_site, hsum, heq, mul_one] at ht
  have hs' : (n : ℚ) * (f u - f v) = n - d := by linarith
  have hdlt : (d : ℚ) < n := by
    linarith [mul_pos (size_pos n) (sub_pos.mpr (lt_of_le_of_lt (lo (u+1)) htop))]
  exact ⟨d, ⟨hd, by exact_mod_cast hdlt, hdn, hdK⟩, hs'⟩

/-! ## Periodic witnesses of every admissible span -/

section Saw
variable {q : ℕ} [NeZero q] [Fact (1 < q)] (φ : ZMod n →+* ZMod q)

def tooth (i : ZMod n) : ℕ := if φ i = 0 then 1 else 0
def saw (i : ZMod n) : ℚ := ((φ i).val - ((q : ℚ) - 1)/2) / q

lemma last_val : (-1 : ZMod q).val = q-1 := by
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]

lemma saw_sum : ∑ i, saw φ i = 0 := by
  have hh (i : ZMod n) : saw φ (-1-i) = -saw φ i := by
    have hv : (φ i).val ≤ q-1 := Nat.le_sub_one_of_lt (φ i).val_lt
    have hq : 1 ≤ q := Nat.succ_le_of_lt (NeZero.pos q)
    have hle : (φ i).val ≤ (-1 : ZMod q).val := by rw [last_val]; exact hv
    unfold saw
    rw [map_sub, map_neg, map_one, ZMod.val_sub hle, last_val, Nat.cast_sub hv,
      Nat.cast_sub hq, Nat.cast_one]
    ring
  have ht := sum_reflect (saw φ) (-1)
  simp only [hh, sum_neg_distrib] at ht
  linarith

omit [NeZero n] in
lemma saw_slope (i : ZMod n) : slope (saw φ) i = 1 / (q : ℚ) - tooth φ i := by
  unfold slope saw tooth
  rw [map_sub, map_one]
  split_ifs with h
  · rw [h, zero_sub, ZMod.val_zero, last_val, Nat.cast_sub (show 1 ≤ q from Nat.succ_le_of_lt (NeZero.pos q))]
    push_cast
    field_simp [size_ne q]
    ring
  · have hv : 1 ≤ (φ i).val := by
      have hx : (φ i).val ≠ 0 := by simpa using h
      omega
    rw [ZMod.val_sub (by rw [ZMod.val_one]; exact hv), ZMod.val_one, Nat.cast_sub hv]
    push_cast
    ring

omit [NeZero n] in
lemma saw_lap (i : ZMod n) : lap (saw φ) i = (tooth φ (i+1) : ℚ) - tooth φ i := by
  rw [lap_slope, saw_slope, saw_slope]
  ring

lemma tooth_sum {d : ℕ} (he : n = d*q) : units (tooth φ) = d := by
  have hh : ∑ i, slope (saw φ) i = 0 := by
    simp only [slope, sum_sub_distrib, sum_sub_site, sub_self]
  simp only [saw_slope, sum_sub_distrib, sum_const_site] at hh
  have hq : (n : ℚ) * (1 / (q : ℚ)) = d := by
    rw [he, Nat.cast_mul]
    field_simp [size_ne q]
  rw [hq] at hh
  unfold units
  exact_mod_cast (show (∑ i, (tooth φ i : ℚ)) = d by linarith)

omit [NeZero n] in
lemma saw_span (hκ : 0 < κ) :
    HasSpan (fun i => -κ * saw φ i) (κ * ((q : ℚ) - 1) / q) ∧
    ∀ i, |κ * saw φ i| ≤ (κ * ((q : ℚ) - 1) / q) / 2 := by
  have hv (i : ZMod n) : ((φ i).val : ℚ) ≤ (q : ℚ) - 1 := by
    have hh : (φ i).val + 1 ≤ q := (φ i).val_lt
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hh)
  have hp (i : ZMod n) : (0 : ℚ) ≤ (φ i).val := Nat.cast_nonneg _
  have hh (i : ZMod n) : |κ * saw φ i| ≤ (κ * ((q : ℚ) - 1) / q) / 2 := by
    rw [saw, abs_le]
    constructor
    · field_simp [size_pos q]
      nlinarith [mul_nonneg hκ.le (hp i)]
    · field_simp [size_pos q]
      nlinarith [mul_le_mul_of_nonneg_left (hv i) hκ.le]
  refine ⟨⟨fun i j => ?_, 0, -1, ?_⟩, hh⟩
  · linarith [(abs_le.mp (hh i)).1, (abs_le.mp (hh j)).2]
  · dsimp only [saw]
    rw [map_zero, map_neg, map_one, ZMod.val_zero, last_val, Nat.cast_sub
      (show 1 ≤ q from Nat.succ_le_of_lt (NeZero.pos q))]
    push_cast
    ring

end Saw

lemma realize (hn : 3 ≤ n) (hκ : 0 < κ) (hb : 0 < b) (r : ℚ) {d : ℕ}
    (hd : Level n K d) :
    ∃ X Y : Moments n, Pair K κ b r X Y ∧
      HasSpan (fun i => reading X i - reading Y i) (κ * ((n : ℚ) - d) / n) ∧
      ∀ i, |reading X i - reading Y i| ≤ (κ * ((n : ℚ) - d) / n) / 2 := by
  obtain ⟨hp,hl,⟨q,he⟩,hK⟩ := hd
  have hq : 1 < q := by
    by_contra! hh
    have h := Nat.mul_le_mul_left d hh
    omega
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq⟩
  let φ := ZMod.castHom (show q ∣ n from ⟨d, he.trans (Nat.mul_comm d q)⟩) (ZMod q)
  let extra : Load n := fun i => if i = 0 then K-d else 0
  let a : Load n := fun i => tooth φ (i+1) + extra i
  let c : Load n := fun i => tooth φ i + extra i
  have hex : ∑ i, extra i = K-d := by simp [extra]
  have hsum : ∑ i, tooth φ i = d := tooth_sum φ he
  have ha : units a = K := by
    have ht : (∑ i, tooth φ (i+1)) = ∑ i, tooth φ i :=
      Equiv.sum_comp (Equiv.addRight 1) (tooth φ)
    simp only [units, a, sum_add_distrib, ht, hsum, hex]
    omega
  have hc : units c = K := by
    simp only [units, c, sum_add_distrib, hsum, hex]
    omega
  have hne : a ≠ c := by
    intro h
    have hh := congrFun h 0
    simp [a, c, tooth] at hh
  have heq : delta a c = saw φ := by
    have hL : lap (delta a c) = lap (saw φ) := by
      funext i
      rw [delta_lap hn ha hc, saw_lap]
      simp [a, c]
    have hm : mass (delta a c) = 0 := by
      simp only [mass, delta, sum_sub_distrib, potential_sum, sub_zero]
    funext i
    have hg := convolution_lap hn 0 (delta a c) i
    rw [hL, convolution_lap hn, hm, show mass (saw φ) = 0 from saw_sum φ] at hg
    apply mul_left_cancel₀ (size_ne n)
    linarith
  have hr : κ * ((n : ℚ) - d) / n = κ * ((q : ℚ) - 1) / q := by
    have hd' : (d : ℚ) ≠ 0 := by positivity
    rw [he, Nat.cast_mul]
    field_simp [size_ne q]
  let X := fields (capacity a) κ b r
  let Y := fields (capacity c) κ b r
  have hX : Solves (capacity a) κ b r X := fields_solve hn _ _ _ _ hb
  have hY : Solves (capacity c) κ b r Y := fields_solve hn _ _ _ _ hb
  refine ⟨X, Y, ⟨a,c,ha,hc,hne,hX,hY⟩, ?_⟩
  simp only [difference hn hb ha hc hX hY, heq, hr, neg_mul, abs_neg]
  simpa only [neg_mul] using saw_span φ hκ

lemma span_exists (u : Vec n) : ∃ s, HasSpan u s := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ u univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ u univ_nonempty
  exact ⟨u i - u j, fun a b => sub_le_sub (hi a (mem_univ a)) (hj b (mem_univ b)), i,j,rfl⟩

lemma small_span (hn : 3 ≤ n) (hκ : 0 < κ) (hb : 0 < b)
    {X Y : Moments n} (hxy : Pair K κ b r X Y) {s : ℚ}
    (hs : s < κ) (hg : HasSpan (fun j => reading X j - reading Y j) s) :
    ∃ d : ℕ, Level n K d ∧ (n : ℚ) * s = κ * ((n : ℚ) - d) := by
  obtain ⟨x,y,hx,hy,hne,hX,hY⟩ := hxy
  obtain ⟨hall,v,u,he⟩ := hg
  simp only [difference hn hb hx hy hX hY] at he hall
  have hi (i : ZMod n) : delta x y i ≤ delta x y u := by
    apply le_of_mul_le_mul_left _ hκ
    linarith [hall v i]
  have lo (i : ZMod n) : delta x y v ≤ delta x y i := by
    apply le_of_mul_le_mul_left _ hκ
    linarith [hall i u]
  have hh : delta x y u - delta x y v < 1 := by
    apply lt_of_mul_lt_mul_left _ hκ.le
    linarith
  obtain ⟨d,hd,ht⟩ := spectrum_bound (delta_lap hn hx hy) hx hne hi lo hh
  refine ⟨d, hd, ?_⟩
  linear_combination κ * ht - (n : ℚ) * he

lemma noise_bound {ε s u v : ℚ} {X Y : Moments n} {z : Vec n}
    (hx : ∀ j, |reading X j + u - z j| ≤ ε)
    (hy : ∀ j, |reading Y j + v - z j| ≤ ε)
    (hs : HasSpan (fun j => reading X j - reading Y j) s) :
    s ≤ 4*ε := by
  obtain ⟨_,i,j,h⟩ := hs
  dsimp only at h
  linarith [(abs_le.mp (hx i)).2, (abs_le.mp (hy i)).1,
    (abs_le.mp (hx j)).1, (abs_le.mp (hy j)).2]

theorem solution : PoreReleaseFollowup3Target := by
  intro n K _ hn hk κ b r hκ hb _
  refine ⟨fun _ hx _ hX => invert hn hb hx hX, ?_, ?_⟩
  · intro s hs
    constructor
    · rintro ⟨X,Y,hxy,hg⟩
      exact small_span hn hκ hb hxy hs hg
    · rintro ⟨d,hd,he⟩
      obtain ⟨X,Y,hxy,hg,_⟩ := realize hn hκ hb r hd
      have hh : s = κ * ((n : ℚ) - d) / n :=
        (eq_div_iff (size_ne n)).mpr ((mul_comm _ _).trans he)
      exact ⟨X,Y,hxy,hh.symm ▸ hg⟩
  · intro ε _ m
    constructor
    · rintro ⟨X,Y,z,u,v,hxy,_,hx,hy⟩
      obtain ⟨s,hs⟩ := span_exists (fun j => reading X j - reading Y j)
      have hu := noise_bound hx hy hs
      have hw := mul_le_mul_of_nonneg_left hu (size_pos n).le
      by_cases ht : s < κ
      · obtain ⟨d,hd,he⟩ := small_span hn hκ hb hxy ht hs
        exact ⟨d,hd,by linarith⟩
      · refine ⟨1, ⟨by decide, by omega, one_dvd _, hk⟩, ?_⟩
        rw [Nat.cast_one]
        linarith [mul_le_mul_of_nonneg_left (le_of_not_gt ht) (size_pos n).le]
    · rintro ⟨d,hd,he⟩
      obtain ⟨X,Y,hxy,_,hs⟩ := realize hn hκ hb r hd
      have hq : κ * ((n : ℚ) - d) / n ≤ 4*ε := (div_le_iff₀ (size_pos n)).mpr (by linarith)
      refine ⟨X,Y,fun j => (reading X j + reading Y j)/2,0,0,hxy,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
      all_goals
        intro j
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp (hs j)).1, (abs_le.mp (hs j)).2]

end PoreReleaseFollowup3
