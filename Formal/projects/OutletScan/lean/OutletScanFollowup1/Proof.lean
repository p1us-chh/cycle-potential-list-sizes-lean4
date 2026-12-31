module

public import OutletScanFollowup1.Target
public import OutletScan.Proof
import Mathlib.Tactic

@[expose] public section

namespace OutletScanFollowup1
open OutletScan Finset

set_option maxHeartbeats 1400000
variable {n K : ℕ} [NeZero n] {x y : Load n} {a b : ZMod n} {ε : ℚ}

def gap (x y : Load n) (i : ZMod n) : ℚ := scan x i - scan y i
def unit (a : ZMod n) : Load n := spike a
def ray (a i : ZMod n) : ℚ := 2 * (spike a i : ℚ) - spike (a+1) i - spike (a-1) i

lemma gap_total (hx : units x = K) (hy : units y = K) : (∑ i, gap x y i) = 0 := by
  simp only [gap,sum_sub_distrib,scan_sum,hx,hy,sub_self]

lemma gap_lap (hn : 3 ≤ n) (hx : units x = K) (hy : units y = K) (i : ZMod n) :
    lap (gap x y) i = (y i : ℚ) - x i := by
  have hh := scan_lap hn x i
  have hg := scan_lap hn y i
  rw [hx] at hh
  rw [hy] at hg
  unfold lap at hh hg ⊢
  unfold gap
  linear_combination hh - hg

lemma detected (hn : 3 ≤ n) (hx : units x = K) (hy : units y = K)
    (h : ∀ i, gap x y i = 0) : x = y := by
  funext i
  have e := gap_lap hn hx hy i
  simp only [lap,h] at e
  exact_mod_cast (show (x i : ℚ) = y i by linarith)

omit [NeZero n] in
lemma site_ne {k : ℕ} (hp : 0 < k) (hk : k < n) : (k : ZMod n) ≠ 0 := by
  exact fun h => hk.not_ge (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff k n).mp h))

omit [NeZero n] in
lemma distinct (hn : 3 ≤ n) (a : ZMod n) : a+1 ≠ a ∧ a-1 ≠ a ∧ a+1 ≠ a-1 := by
  have h₁ : (1 : ZMod n) ≠ 0 := by simpa using site_ne (by decide : 0 < 1) (by omega : 1<n)
  have h₂ : (2 : ZMod n) ≠ 0 := by simpa using site_ne (by decide : 0 < 2) (by omega : 2<n)
  refine ⟨by simpa using h₁,by simpa using h₁,fun h => h₂ ?_⟩
  linear_combination (norm := ring) h

lemma spike_sum (a : ZMod n) : ∑ i, spike a i = 1 := by simp [spike]

omit [NeZero n] in
lemma spike_cast (a : ZMod n) (i : ZMod n) :
    (spike a i : ℚ) = if i=a then 1 else 0 := by simp [spike]

omit [NeZero n] in
lemma charged (hn : 3 ≤ n) (a : ZMod n) : ray a a = 2 ∧ ray a (a+1) = -1 := by
  obtain ⟨hp,hm,hd⟩ := distinct hn a
  simp [ray,spike,hp,hp.symm,hm.symm,hd]

/-- A unit move at a changes the entire response by a centered point mass. -/
lemma ray_scan (hn : 3 ≤ n) (a i : ZMod n) :
    (∑ j, ray a j * arc (j-i)) = 1 - (n : ℚ) * spike a i := by
  have ht := lap_arc hn (a-i)
  simp only [lap,sub_eq_zero] at ht
  simp only [ray,sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  have h (k : ZMod n) : (∑ j, (spike k j : ℚ)*arc (j-i)) = arc (k-i) := by simp [spike]
  rw [h,h,h,show a+1-i = a-i+1 by abel,show a-1-i = a-i-1 by abel,ht,spike_cast]
  by_cases he : a=i
  · simp [he]
  simp [he,Ne.symm he]

lemma gap_form (x y : Load n) (i : ZMod n) :
    gap x y i = (∑ j, ((x j : ℚ)-y j) * arc (j-i)) / n := by
  simp only [gap,scan,sub_mul,sum_sub_distrib,sub_div]

lemma move_signal (hn : 3 ≤ n) {c : ℚ} (ha : ∀ i, (x i : ℚ)-y i = c*ray a i)
    (i : ZMod n) : gap x y i = c*((1 : ℚ)/n - spike a i) := by
  rw [gap_form]
  simp only [ha,mul_assoc,← mul_sum,ray_scan hn]
  field_simp [size_ne n]

lemma increment_int (hn : 3 ≤ n) (hx : units x = K) (hy : units y = K) (i : ZMod n) :
    ∃ k : ℤ, (n:ℚ) * (gap x y (i+1)-gap x y i) = k := by
  refine ⟨(residueMass y i:ℤ)-residueMass x i,?_⟩
  unfold gap
  have h := step_formula hn x i
  have e := step_formula hn y i
  rw [hx,eq_div_iff (size_ne n)] at h
  rw [hy,eq_div_iff (size_ne n)] at e
  push_cast
  linarith

lemma slope_int (hn : 3 ≤ n) (hx : units x = K) (hy : units y = K) (i j : ZMod n) :
    ∃ k : ℤ, (gap x y (i+1)-gap x y i) - (gap x y (j+1)-gap x y j) = k := by
  obtain ⟨a,h₁⟩ := step_base hn x i
  obtain ⟨b,h₂⟩ := step_base hn x j
  obtain ⟨c,h₃⟩ := step_base hn y i
  obtain ⟨d,h₄⟩ := step_base hn y j
  rw [hx,base] at h₁ h₂
  rw [hy,base] at h₃ h₄
  refine ⟨a-b-c+d,?_⟩
  unfold gap
  push_cast
  linear_combination h₁-h₂-h₃+h₄

/-! ## One calibrated erasure -/

lemma int_small {z : ℤ} (h : |(z : ℚ)| < 1) : z = 0 := by
  have he : |z| < 1 := by exact_mod_cast h
  rw [abs_lt] at he
  omega

lemma all_int (hn : 3 ≤ n) (hx : units x = K) (hy : units y = K)
    {u : ZMod n} (h : gap x y (u+1) = gap x y u) (i : ZMod n) :
    ∃ k : ℤ, (n:ℚ) * gap x y i = k := by
  have aux (j : ZMod n) : ∃ k : ℤ, gap x y j-gap x y i = k := by
    suffices hh : ∀ l : ℕ, ∃ k : ℤ, gap x y (i+l)-gap x y i = k by
      simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using hh (j-i).val
    intro l
    induction l with
    | zero => exact ⟨0,by simp⟩
    | succ l ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨w,hw⟩ := slope_int hn hx hy (i+l) u
      rw [h] at hw
      refine ⟨k+w,?_⟩
      rw [Int.cast_add,Nat.cast_succ,←add_assoc]
      linarith
  choose f hf using aux
  refine ⟨-∑ j, f j,?_⟩
  have hh := sum_congr (s₁:=univ) rfl (fun j _ => hf j)
  rw [sum_sub_distrib,gap_total hx hy,sum_const_site] at hh
  rw [Int.cast_neg,Int.cast_sum]
  linarith

lemma triple (hn : 4 ≤ n) (hx : units x = K) (hy : units y = K)
    (h : ∀ i, i ≠ a → (n:ℚ) * |gap x y i| < 1) :
    ∃ u, gap x y (u+1) = gap x y u := by
  let p := a+1
  let q := p+1
  let r := q+1
  have h₁ : p ≠ a := (distinct (by omega) a).1
  have h₂ : q ≠ a := by
    have he : (2 : ZMod n) ≠ 0 := by simpa using site_ne (by decide : 0<2) (by omega : 2<n)
    rw [show q=a+2 by unfold q p; ring]
    simpa using he
  have h₃ : r ≠ a := by
    have he : (3 : ZMod n) ≠ 0 := by simpa using site_ne (by decide : 0<3) (by omega : 3<n)
    rw [show r=a+3 by unfold r q p; ring]
    simpa using he
  have ht (i : ZMod n) (hi : i ≠ a) : -1 < (n:ℚ)*gap x y i ∧ (n:ℚ)*gap x y i < 1 := by
    rw [← abs_lt, abs_mul,abs_of_pos (size_pos n)]
    exact h i hi
  have hp := ht _ h₁
  have hq := ht _ h₂
  have hr := ht _ h₃
  have hn' : (4:ℚ) ≤ n := by exact_mod_cast hn
  obtain ⟨k,hk⟩ := slope_int (by omega) hx hy p q
  change (gap x y q-gap x y p) - (gap x y r-gap x y q) = k at hk
  have hzero : k = 0 := by
    apply int_small
    rw [abs_lt]
    have hg := congrArg (fun w : ℚ => (n:ℚ)*w) hk
    constructor <;> apply lt_of_mul_lt_mul_left _ (size_pos n).le <;> linarith
  rw [hzero,Int.cast_zero] at hk
  obtain ⟨m,hm⟩ := increment_int (by omega) hx hy p
  change (n:ℚ)*(gap x y q-gap x y p) = m at hm
  have hm' : m = 0 := by
    apply int_small
    rw [abs_lt]
    have hg := congrArg (fun w : ℚ => (n:ℚ)*w) hk
    constructor <;> linarith
  rw [hm',Int.cast_zero] at hm
  exact ⟨p,sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (size_ne n))⟩

lemma triangle (hn : n = 3) (hx : units x = K) (hy : units y = K) (i : ZMod n) :
    ∃ k : ℤ, (n:ℚ) * gap x y i = k := by
  subst n
  obtain ⟨hp,hm,hd⟩ := distinct (by decide) i
  have h₁ : (univ : Finset (ZMod 3)) = {i,i+1,i-1} := by
    symm
    apply eq_univ_of_card
    simp [Ne.symm hp, Ne.symm hm,hd,ZMod.card]
  have hs := gap_total hx hy
  rw [h₁] at hs
  simp only [sum_insert (show i ∉ ({i+1,i-1} : Finset (ZMod 3)) by simp [Ne.symm hp, Ne.symm hm]),
    sum_insert (show i+1 ∉ ({i-1} : Finset (ZMod 3)) by simp [hd]),sum_singleton] at hs
  have hl := gap_lap (by decide) hx hy i
  unfold lap at hl
  refine ⟨(y i:ℤ)-x i,?_⟩
  push_cast
  linarith

lemma one_lower (hn : 3 ≤ n) (hd : Different K x y)
    (h : ∀ i, i ≠ a → (n:ℚ) * |gap x y i| < 1) : False := by
  obtain ⟨hx,hy,hne⟩ := hd
  have hi (i : ZMod n) : ∃ k : ℤ, (n:ℚ)*gap x y i = k := by
    rcases hn.eq_or_lt with h'|h'
    · exact triangle h'.symm hx hy i
    obtain ⟨u,hu⟩ := triple h' hx hy h
    exact all_int hn hx hy hu i
  have hz (i : ZMod n) (he : i ≠ a) : gap x y i = 0 := by
    obtain ⟨k,hk⟩ := hi i
    have hk' : k = 0 := int_small (by rw [← hk,abs_mul,abs_of_pos (size_pos n)];exact h i he)
    rw [hk', Int.cast_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left (size_ne n)
  apply hne
  apply detected hn hx hy
  intro i
  by_cases h' : i = a
  · subst i
    rw [← gap_total hx hy]
    exact (sum_eq_single_of_mem a (mem_univ _) (fun j _ hj => hz j hj)).symm
  exact hz i h'

lemma cost_le_site (x : Load n) (i : ZMod n) : x i ≤ units x :=
  single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma single_load (hx : units x = 1) : ∃ i, x = spike i := by
  have hp : ∃ i, x i ≠ 0 := by
    by_contra! hh
    simp [units,hh] at hx
  obtain ⟨i,hi⟩ := hp
  have h₁ : x i = 1 := by have he := cost_le_site x i; omega
  have he : ∑ k ∈ univ.erase i, x k = 0 := by
    have h := sum_erase_add (univ : Finset (ZMod n)) x (mem_univ i)
    unfold units at hx
    omega
  refine ⟨i,?_⟩
  funext j
  by_cases h : j=i
  · simp [h,spike,h₁]
  · have hj := (sum_eq_zero_iff_of_nonneg (f := x) (fun a _ => Nat.zero_le _)).mp he j
      (mem_erase.mpr ⟨h,mem_univ j⟩)
    simp [spike,h,hj]

lemma unit_scan (s i : ZMod n) : scan (spike s) i = arc (s-i) / n := by
  simp [scan,spike]

lemma arc_ge {u : ZMod n} (hu : u ≠ 0) : (n:ℚ)-1 ≤ 2*arc u := by
  have ha : 1 ≤ u.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero _).mp hu)
  have hh : u.val + 1 ≤ n := u.val_lt
  have h₁ : 1 ≤ (u.val:ℚ) := by exact_mod_cast ha
  have h₂ : (u.val:ℚ)+1 ≤ n := by exact_mod_cast hh
  unfold arc
  linarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

lemma single_lower (hd : Different 1 x y)
    (h : ∀ i, i ≠ a → |gap x y i| ≤ 2*ε) : (n:ℚ)-1 ≤ 4*n*ε := by
  obtain ⟨hx,hy,hne⟩ := hd
  obtain ⟨s,rfl⟩ := single_load hx
  obtain ⟨t,rfl⟩ := single_load hy
  have hst : s ≠ t := by intro e; exact hne (by rw [e])
  by_cases he : t = a
  · have hi := h s (he ▸ hst)
    rw [gap,unit_scan,unit_scan,sub_self,arc_zero,zero_div,zero_sub,abs_neg] at hi
    have hle := (div_le_iff₀ (size_pos n)).mp (abs_le.mp hi).2
    linarith [arc_ge (sub_ne_zero.mpr (Ne.symm hst))]
  · have hi := h t he
    rw [gap,unit_scan,unit_scan,sub_self,arc_zero,zero_div,sub_zero] at hi
    have hle := (div_le_iff₀ (size_pos n)).mp (abs_le.mp hi).2
    linarith [arc_ge (sub_ne_zero.mpr hst)]

lemma midpoint (a : ZMod n) (hd : Different K x y)
    (h : ∀ i, i ≠ a → |gap x y i| ≤ 2*ε) : FailsOne a K ε := by
  refine ⟨x,y,fun i => (scan x i + scan y i)/2,hd,fun i hi => ?_⟩
  have he := abs_le.mp (h i hi)
  unfold gap at he
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

lemma single_upper (hn : 3 ≤ n) (h : (n:ℚ)-1 ≤ 4*n*ε) (a : ZMod n) :
    FailsOne a 1 ε := by
  have he := (distinct hn a).1
  have hd : Different 1 (spike a) (spike (a+1)) := by
    refine ⟨spike_sum _,spike_sum _,fun hh => ?_⟩
    have ee := congrFun hh a
    simp [spike,Ne.symm he] at ee
  apply midpoint a hd
  intro i _
  have ht := step_arc hn (a+1-i)
  rw [show a+1-i-1=a-i by abel] at ht
  rw [gap,unit_scan,unit_scan,← sub_div,ht,abs_div,abs_of_pos (size_pos n),
    div_le_iff₀ (size_pos n),abs_le]
  have hv : ((-(a+1-i)).val : ℚ)+1 ≤ n := by
    exact_mod_cast (show (-(a+1-i)).val+1 ≤ n from (-(a+1-i)).val_lt)
  constructor <;> linarith [Nat.cast_nonneg (α := ℚ) (-(a+1-i)).val]

lemma first_move (hn : 3 ≤ n) (hK : 2 ≤ K) (a : ZMod n) :
    ∃ x y : Load n, Different K x y ∧ ∀ i, (x i : ℚ)-y i = 1 * ray a i := by
  let extra := fun i : ZMod n => (K-2)*spike a i
  let x : Load n := fun i => 2*spike a i + extra i
  let y : Load n := fun i => spike (a+1) i + spike (a-1) i + extra i
  have hh (i) : (x i:ℚ) - y i = 1 * ray a i := by
    simp only [x,y,ray,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine ⟨x,y,⟨?_,?_,?_⟩,hh⟩
  · simp only [x,units,extra,sum_add_distrib,←mul_sum,spike_sum,mul_one]; omega
  · simp only [y,units,extra,sum_add_distrib,←mul_sum,spike_sum,mul_one]; omega
  · intro e
    have ht := hh a
    rw [e,(charged hn a).1] at ht
    linarith

lemma calibrated (hn : 3 ≤ n) (hk : 0 < K) (a : ZMod n) :
    FailsOne a K ε ↔ (if K=1 then (n:ℚ)-1 else 2) ≤ 4*n*ε := by
  constructor
  · rintro ⟨x,y,z,hd,h⟩
    have hh (i) (hi : i ≠ a) : |gap x y i| ≤ 2*ε := by
      have hx := abs_le.mp (h i hi).1
      have hy := abs_le.mp (h i hi).2
      rw [gap,abs_le]; constructor <;> linarith
    split_ifs with hK
    · subst K; exact single_lower hd hh
    · by_contra! he
      exact one_lower hn hd (a:=a) (fun i hi =>
        by linarith [mul_le_mul_of_nonneg_left (hh i hi) (size_pos n).le])
  · split_ifs with hK
    · subst K; intro h; exact single_upper hn h a
    · intro h
      obtain ⟨x,y,hd,hr⟩ := first_move hn (by omega : 2 ≤ K) a
      apply midpoint a hd
      intro i hi
      rw [move_signal hn hr,spike_cast,ite_eq_right hi,sub_zero,one_mul,abs_of_pos
        (one_div_pos.mpr (size_pos n)), div_le_iff₀ (size_pos n)]
      linarith

/-! ## Losing the baseline -/

omit [NeZero n] in
lemma lap_point (a i : ZMod n) :
    lap (fun j => (spike a j : ℚ)) i = ray a i := by
  simp only [lap,ray,spike_cast,show i+1=a ↔ i=a-1 from eq_sub_iff_add_eq.symm,
    show i-1=a ↔ i=a+1 from sub_eq_iff_eq_add]
  ring

lemma free_iff (hn : 3 ≤ n) (hx : units x = K) (hy : units y = K) (a : ZMod n) :
    SameShape a x y ↔ LocalMove a x y := by
  constructor
  · rintro ⟨c,hc⟩
    let q := c - gap x y a
    have hg (i : ZMod n) : gap x y i = c - q * spike a i := by
      by_cases h : i=a
      · simp [h,q,spike]
      · simp [gap,hc i h,spike,h]
    have he (i : ZMod n) : (x i:ℚ)-y i = q * ray a i := by
      have ht := gap_lap hn hx hy i
      simp only [lap,hg] at ht
      rw [← lap_point]
      unfold lap
      linarith
    have hq : ((y (a+1) : ℤ) - x (a+1) : ℤ) = (q : ℚ) := by
      have hh := he (a+1)
      rw [(charged hn a).2] at hh
      push_cast
      linarith
    refine ⟨(y (a+1):ℤ)-x (a+1),fun i => ?_⟩
    have hh := he i
    rw [←hq,ray] at hh
    exact_mod_cast hh
  · rintro ⟨k,hk⟩
    have he (i) : (x i:ℚ)-y i = (k:ℚ)*ray a i := by unfold ray; exact_mod_cast hk i
    refine ⟨(k:ℚ)*(1/n),fun i hi => ?_⟩
    change gap x y i = _
    rw [move_signal hn he,spike_cast,ite_eq_right hi,sub_zero]

lemma free_price (hn : 3 ≤ n) (a : ZMod n) (K : ℕ) :
    (∃ x y, Different K x y ∧ SameShape a x y) ↔ 2 ≤ K := by
  constructor
  · rintro ⟨x,y,⟨hx,hy,hne⟩,he⟩
    obtain ⟨k,hk⟩ := (free_iff hn hx hy a).mp he
    have hnz : k ≠ 0 := by
      intro h
      apply hne
      funext i
      have hh := hk i
      rw [h,zero_mul] at hh
      omega
    obtain ⟨hp,hm,_⟩ := distinct hn a
    have hh := hk a
    simp only [spike,Ne.symm hp,Ne.symm hm,↓reduceIte,Nat.cast_one,Nat.cast_zero] at hh
    have hu := cost_le_site x a
    have hv := cost_le_site y a
    omega
  · intro h
    obtain ⟨x,y,hd,hr⟩ := first_move hn h a
    refine ⟨x,y,hd,(1:ℚ)/n,fun i hi => ?_⟩
    change gap x y i = _
    rw [move_signal hn hr,spike_cast,ite_eq_right hi,sub_zero,one_mul]

/-! ## Two calibrated erasures -/

/-- Delete common neighbours before counting the positive and negative masses. -/
def kept (u v i : ZMod n) : ℕ := if u=v then 0 else spike u i

def side (a b i : ZMod n) : ℕ :=
  2*spike a i + kept (b+1) (a-1) i + kept (b-1) (a+1) i

def twins (a b : ZMod n) : Prop := n = 3 ∨ (n = 4 ∧ twoSteps a b = true)

omit [NeZero n] in
lemma kept_diff (u v i : ZMod n) :
    (kept u v i:ℚ)-kept v u i = (spike u i:ℚ)-spike v i := by
  by_cases he : u=v
  · simp [he]
  · simp [kept,he,Ne.symm he]

omit [NeZero n] in
lemma side_eq (a b i : ZMod n) : (side a b i:ℚ)-side b a i = ray a i - ray b i := by
  unfold side ray
  push_cast
  linarith [kept_diff (b+1) (a-1) i, kept_diff (b-1) (a+1) i]

omit [NeZero n] in
lemma disjoint (hn : 3 ≤ n) (hab : a ≠ b) (i : ZMod n) :
    side a b i = 0 ∨ side b a i = 0 := by
  obtain ⟨ha,ha',_⟩ := distinct hn a
  obtain ⟨hb,hb',_⟩ := distinct hn b
  have h₁ : a+1 ≠ b+1 := by simpa
  have h₂ : a-1 ≠ b-1 := by simpa
  unfold side kept spike
  grind

omit [NeZero n] in
lemma two_symm (a b : ZMod n) : twoSteps a b = twoSteps b a := by
  unfold twoSteps
  simp [eq_comm,or_comm]

omit [NeZero n] in
lemma other_distances (hn : 3 ≤ n) (hx : ¬ twins a b) :
    ¬ (b+1 = a-1 ∧ b-1 = a+1) ∧
    (b+1 ≠ a ∧ b+1 ≠ a-1 ∨ b-1 ≠ a ∧ b-1 ≠ a+1) := by
  have hn' : 4 ≤ n := by unfold twins at hx; omega
  have h₂ : (2 : ZMod n) ≠ 0 := by simpa using site_ne (by decide : 0<2) (by omega : 2<n)
  have h₃ : (3 : ZMod n) ≠ 0 := by simpa using site_ne (by decide : 0<3) (by omega : 3<n)
  have h₄ : ¬(b+1=a-1 ∧ b-1=a+1) := by
    rintro ⟨hp,hm⟩
    have hh : 4 < n := by
      have he : twoSteps a b = true := by simp [twoSteps,hp]
      have hf : n ≠ 4 := fun h => hx (Or.inr ⟨h,he⟩)
      omega
    have he : (4 : ZMod n) ≠ 0 := by simpa using site_ne (by decide : 0<4) hh
    apply he
    linear_combination (norm := ring) hp - hm
  refine ⟨h₄,?_⟩
  by_contra! h
  by_cases he : b+1=a
  · by_cases hf : b-1=a
    · apply h₂
      linear_combination (norm := ring) he-hf
    · have hf' := h.2 hf
      apply h₃
      linear_combination (norm := ring) he-hf'
  · have hp := h.1 he
    by_cases hf : b-1=a
    · apply h₃
      linear_combination (norm := ring) hp-hf
    exact h₄ ⟨hp,h.2 hf⟩

lemma side_units (hn : 3 ≤ n) (hx : ¬twins a b) : units (side a b) = price a b := by
  have hk (u v : ZMod n) : ∑ i, kept u v i = if u=v then 0 else 1 := by
    by_cases he : u=v <;> simp [kept,he,spike_sum]
  simp only [units,side,sum_add_distrib,← mul_sum,spike_sum,hk]
  rw [price,ite_eq_right (show ¬(n=3 ∨ n=4 ∧ twoSteps a b = true) from hx)]
  have hh := (other_distances hn hx).1
  unfold twoSteps
  split_ifs <;> simp_all

omit [NeZero n] in
lemma generic_leaf (hn : 3 ≤ n) (hx : ¬ twins a b) : ∃ i, side a b i = 1 := by
  obtain ⟨_,_,h⟩ := distinct hn b
  rcases (other_distances hn hx).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨b+1,by simp [side,kept,h₁,h₂,spike,h]⟩
  · exact ⟨b-1,by simp [side,kept,h₁,h₂,spike,Ne.symm h]⟩

omit [NeZero n] in
lemma twins_symm (a b : ZMod n) : twins a b ↔ twins b a := by
  unfold twins
  rw [two_symm]

omit [NeZero n] in
lemma price_symm (a b : ZMod n) : price a b = price b a := by
  unfold price
  rw [two_symm]

lemma two_gap (hx : units x = K) (hy : units y = K) (he : a ≠ b)
    (hh : ∀ i, i ≠ a → i ≠ b → scan x i = scan y i) :
    ∀ i, gap x y i = gap x y b * ((spike b i : ℚ) - spike a i) := by
  have h₁ : (∑ i ∈ univ.erase a, gap x y i) = gap x y b := by
    refine sum_eq_single_of_mem b (mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩) ?_
    intro i hi h
    exact sub_eq_zero.mpr (hh i (mem_erase.mp hi).1 h)
  have hs := sum_erase_add (univ : Finset (ZMod n)) (gap x y) (mem_univ a)
  rw [h₁,gap_total hx hy] at hs
  intro i
  by_cases hi : i=a
  · rw [hi]; simp [spike,he]; linarith
  by_cases hj : i=b
  · rw [hj]; simp [spike,Ne.symm he]
  simp [gap,spike,hi,hj,hh i hi hj]

lemma necessary (hn : 3 ≤ n) (hd : Different K x y) (he : a ≠ b) (hx : ¬ twins a b)
    (hh : ∀ i, i ≠ a → i ≠ b → scan x i = scan y i) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ i : ZMod n, (x i:ℤ)-y i =
      k*((side a b i:ℤ) - side b a i) := by
  obtain ⟨h₁,h₂,hnx⟩ := hd
  have hg := two_gap h₁ h₂ he hh
  have hf (i : ZMod n) :
      (x i:ℚ)-y i = gap x y b * ((side a b i:ℚ)-side b a i) := by
    have ht := gap_lap hn h₁ h₂ i
    rw [lap,hg i,hg (i+1),hg (i-1)] at ht
    rw [side_eq,← lap_point,← lap_point]
    unfold lap
    linarith
  obtain ⟨i,hi⟩ := generic_leaf hn hx
  have hj := (disjoint hn he i).resolve_left (by omega)
  have heq : (((x i:ℤ) - y i:ℤ) : ℚ) = gap x y b := by
    simpa only [Int.cast_sub,Int.cast_natCast,hi,hj,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one]
      using hf i
  refine ⟨(x i:ℤ)-y i,?_,?_⟩
  · intro hz
    rw [hz,Int.cast_zero] at heq
    apply hnx
    funext j
    have ht := hf j
    rw [←heq,zero_mul] at ht
    exact_mod_cast sub_eq_zero.mp ht
  · intro j
    have ht := hf j
    rw [←heq] at ht
    exact_mod_cast ht

lemma size_lower (hn : 3 ≤ n) (hab : a ≠ b) (ht : ¬twins a b)
    (hx : units x = K) {k : ℤ} (hk : 1 ≤ k)
    (he : ∀ i : ZMod n, (x i:ℤ)-y i = k*((side a b i:ℤ) - side b a i)) :
    price a b ≤ K := by
  rw [← side_units hn ht,←hx,units,units]
  refine sum_le_sum ?_
  intro i _
  rcases disjoint hn hab i with h|h
  · rw [h]; exact Nat.zero_le _
  · have hh := he i
    rw [h, Nat.cast_zero, sub_zero] at hh
    have hi := mul_le_mul_of_nonneg_right hk (show (0:ℤ) ≤ side a b i by positivity)
    omega

lemma two_lower (hn : 3 ≤ n) (hab : a ≠ b) (hf : FailsTwo a b K) : price a b ≤ K := by
  obtain ⟨x,y,⟨hx,hy,hne⟩,hh⟩ := hf
  by_cases ht : twins a b
  · unfold twins at ht
    rw [price,ite_eq_left ht]
    by_contra! h
    apply hne
    funext i
    have hp := cost_le_site x i
    have hq := cost_le_site y i
    omega
  obtain ⟨k,hk,h⟩ := necessary hn ⟨hx,hy,hne⟩ hab ht hh
  by_cases he : 1 ≤ k
  · exact size_lower hn hab ht hx he h
  · rw [price_symm]
    apply size_lower (y:=y) hn (Ne.symm hab) (mt (twins_symm b a).mp ht) hx
      (show 1 ≤ -k by omega)
    intro i
    linear_combination h i

lemma pad_pair (a b : ZMod n) {m : ℕ} (h : Different m x y)
    (hh : ∀ i, i ≠ a → i ≠ b → scan x i = scan y i) (hk : m ≤ K) : FailsTwo a b K := by
  let extra := fun i : ZMod n => (K-m)*spike a i
  let X := fun i => x i + extra i
  let Y := fun i => y i + extra i
  obtain ⟨hx,hy,hne⟩ := h
  unfold units at hx hy
  refine ⟨X,Y,⟨?_,?_,?_⟩,?_⟩
  · simp only [X,units,extra,sum_add_distrib,←mul_sum,spike_sum,hx]; omega
  · simp only [Y,units,extra,sum_add_distrib,←mul_sum,spike_sum,hy]; omega
  · intro e
    exact hne (funext (fun i => Nat.add_right_cancel (congrFun e i)))
  · intro i hi hj
    have he : gap X Y i = gap x y i := by simp [gap_form,X,Y]
    apply sub_eq_zero.mp
    exact he.trans (sub_eq_zero.mpr (hh i hi hj))

lemma triangle_test :
    ∀ p q j : ZMod 3, j ≠ p → j ≠ q → arc (p-j) = arc (q-j) := by decide +kernel

lemma square_test :
    ∀ p q j : ZMod 4, twoSteps p q = true → j ≠ p → j ≠ q →
      arc (p-j) = arc (q-j) := by decide +kernel

lemma tiny_eq (hs : twins a b) (i : ZMod n) (hi : i ≠ a) (hj : i ≠ b) :
    arc (a-i) = arc (b-i) := by
  rcases hs with h|⟨h,ht⟩
  · subst n
    exact triangle_test a b i hi hj
  · subst n
    exact square_test a b i ht hi hj

lemma two_upper (hn : 3 ≤ n) (hab : a ≠ b) (hp : price a b ≤ K) : FailsTwo a b K := by
  by_cases ht : twins a b
  · unfold twins at ht
    rw [price,ite_eq_left ht] at hp
    apply pad_pair (x:=spike a) (y:=spike b) a b _ _ hp
    · refine ⟨spike_sum _,spike_sum _,fun h => ?_⟩
      have he := congrFun h a
      simp [spike,hab] at he
    · intro i hi hj
      rw [unit_scan,unit_scan,tiny_eq ht i hi hj]
  · apply pad_pair (x:=side a b) (y:=side b a) a b _ _ hp
    · refine ⟨side_units hn ht,?_,?_⟩
      · rw [side_units hn (mt (twins_symm b a).mp ht),price_symm]
      · intro he
        obtain ⟨i,hi⟩ := generic_leaf hn ht
        have hd := disjoint hn hab i
        rw [←he,hi] at hd
        omega
    · intro i hi hj
      apply sub_eq_zero.mp
      change gap (side a b) (side b a) i = 0
      rw [gap_form]
      simp only [side_eq,sub_mul,sum_sub_distrib,ray_scan hn,spike_cast,
        ite_eq_right hi,ite_eq_right hj,sub_self,zero_div]

theorem solution : OutletScanFollowup1Target := by
  intro n K _ hn a
  exact ⟨fun hk _ _ => calibrated hn hk a,fun _ _ hx hy => free_iff hn hx hy a,
    free_price hn a K, fun _ hab => ⟨two_lower hn hab,two_upper hn hab⟩⟩

end OutletScanFollowup1
