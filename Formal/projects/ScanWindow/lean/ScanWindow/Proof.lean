module

public import ScanWindow.Target
public import ScanSaturation.Proof
public import WindowRank.Proof
import Mathlib.Tactic

@[expose] public section

namespace ScanWindow
open Finset OutletScan CriticalScan ScanSaturation

variable {n m q p e r d x y : ℕ}

set_option maxHeartbeats 1150000

/-! ## Digit tests for violations of arbitrary divisor congruences -/

lemma largest_exists (hn : 2 ≤ n) : ∃ q, Largest n q := by
  let F := n.divisors.filter Nat.Prime
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hm : p ∈ F := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpn,by omega⟩,hp⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image F id ⟨p,hm⟩
  obtain ⟨hqn,hprime⟩ := mem_filter.mp hq
  exact ⟨q,hprime,(Nat.mem_divisors.mp hqn).1,fun t ht hd =>
    hmax t (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,ht⟩)⟩

lemma step_factor (hn : 2 ≤ n) (hq : Largest n q) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n = q*m := by
  obtain ⟨m,hm⟩ := hq.2.1
  have hp : 0 < m := by
    by_contra! hu
    rw [show m=0 by omega,mul_zero] at hm
    omega
  exact ⟨m,hp,by rw [hm]; exact lt_mul_of_one_lt_left hp hq.1.one_lt,hm⟩

/-- A divisor appearing for the first time after adjoining one p factor
must contain the entire new p-power. -/
lemma new_divisor (hp : p.Prime) (hd : d ∣ p^(e+1)*r) (hold : ¬d ∣ p^e*r) :
    ∃ j, j ∣ r ∧ d = p^(e+1)*j := by
  obtain ⟨c,hc⟩ := hd
  have hu : ¬p ∣ c := by
    rintro ⟨t,ht⟩
    apply hold
    refine ⟨t,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [ht,pow_succ] at hc
    linear_combination hc
  have hg := (hp.coprime_iff_not_dvd.mpr hu).pow_left (e+1)
  have hdiv : p^(e+1) ∣ d :=
    hg.dvd_of_dvd_mul_right (show p^(e+1) ∣ d*c by rw [← hc]; exact dvd_mul_right _ _)
  obtain ⟨j,hj⟩ := hdiv
  refine ⟨j,⟨c,?_⟩,hj⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (e+1))
  rw [hc,hj,mul_assoc]

def digit (hp : p.Prime) (e x : ℕ) : Fin p :=
  ⟨x % p^(e+1) / p^e,by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos e),← pow_succ']
    exact Nat.mod_lt x (pow_pos hp.pos _)⟩

lemma digit_equal (hp : p.Prime) (h : x ≡ y [MOD p^(e+1)]) :
    digit hp e x = digit hp e y := by
  apply Fin.ext
  exact congrArg (fun t => t / p^e) (show x % p^(e+1) = y % p^(e+1) from h)

lemma digit_join (hp : p.Prime) (h : x ≡ y [MOD p^e])
    (he : digit hp e x = digit hp e y) : x ≡ y [MOD p^(e+1)] := by
  let d := p^(e+1)
  have hd : p^e ∣ d := by unfold d; rw [pow_succ]; exact dvd_mul_right _ _
  have ht : x % d / p^e = y % d / p^e := congrArg Fin.val he
  unfold Nat.ModEq at *
  calc
    _ = (x % d) % p^e + p^e * (x % d / p^e) := (Nat.mod_add_div _ _).symm
    _ = _ := by
      rw [Nat.mod_mod_of_dvd x hd,h,← Nat.mod_mod_of_dvd y hd,ht,Nat.mod_add_div]

/-- A coordinate system of cardinality m. Congruence of inputs modulo
a divisor forces some coordinates to agree. Preserving each such agreement
is sufficient to preserve the divisor congruence. -/
def Coordinates (m : ℕ) : Prop :=
  ∃ (I : Type) (_f : Fintype I) (d : I → ℕ) (s : ℕ → (i : I) → Fin (d i)),
    (∀ i, 2 ≤ d i) ∧ (∏ i, d i) = m ∧
    ∀ x y u v : ℕ, (∀ i, s x i = s y i → s u i = s v i) →
      ∀ a : ℕ, a ∣ m → x ≡ y [MOD a] → u ≡ v [MOD a]

lemma coordinates_step (hp : p.Prime) (hc : ¬ p ∣ r)
    (h : Coordinates (p^e*r)) : Coordinates (p^(e+1)*r) := by
  obtain ⟨I,hI,d,s,hd,hprod,ht⟩ := h
  let d' : Option I → ℕ := fun i => match i with
    | none => p
    | some k => d k
  let s' : ℕ → (i : Option I) → Fin (d' i) := fun x i => match i with
    | none => digit hp e x
    | some k => s x k
  refine ⟨Option I,inferInstance,d',s',?_,?_,?_⟩
  · rintro (_|i)
    · exact hp.two_le
    · exact hd i
  · rw [Fintype.prod_option]
    change p * ∏ i, d i = _
    rw [hprod,pow_succ',mul_assoc]
  intro x y u v h₀ a ha hxy
  have hs := ht x y u v (fun i => h₀ (some i))
  by_cases h' : a ∣ p^e*r
  · exact hs a h' hxy
  obtain ⟨j,hj,rfl⟩ := new_divisor hp ha h'
  have hpow : p^e ∣ p^(e+1) := by rw [pow_succ]; exact dvd_mul_right _ _
  have hp₁ : x ≡ y [MOD p^(e+1)] := Nat.ModEq.of_dvd (dvd_mul_right _ _) hxy
  have hp₂ : u ≡ v [MOD p^e] :=
    hs _ (dvd_mul_right _ _) (Nat.ModEq.of_dvd hpow hp₁)
  have hp₃ : u ≡ v [MOD p^(e+1)] := digit_join hp hp₂ (h₀ none (digit_equal hp hp₁))
  have hj' : u ≡ v [MOD j] :=
    hs _ (hj.trans (dvd_mul_left _ _)) (Nat.ModEq.of_dvd (dvd_mul_left _ _) hxy)
  have hcop : (p^(e+1)).Coprime j :=
    (hp.coprime_iff_not_dvd.mpr (fun e => hc (e.trans hj))).pow_left _
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp₃,hj'⟩

lemma coordinates (m : ℕ) (hm : 0 < m) : Coordinates m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 1
    · subst m
      refine ⟨Empty,inferInstance,(fun _ => 2),(fun _ i => nomatch i),
        (fun i => nomatch i),by simp,?_⟩
      intro x y u v _ a ha _
      rw [Nat.dvd_one.mp ha]
      unfold Nat.ModEq
      omega
    have hg : 2 ≤ m := by omega
    obtain ⟨p,hp⟩ := largest_exists hg
    obtain ⟨w,hw,hwm,hp'⟩ := step_factor hg hp
    obtain ⟨e,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw.ne' p hp.1.ne_one
    have hstep := ih w hwm hw
    rw [he] at hstep
    rw [hp',he,← mul_assoc,← pow_succ']
    exact coordinates_step hp.1 hr hstep

lemma capacity (hN : n ≠ 0) (hq : Largest n q)
    {U : Type} [Fintype U] {i b : U → ℕ} (h : Avoids n i b) :
    Fintype.card U ≤ n/q := by
  have hn := hq.1.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hq.2.1)
  obtain ⟨m,hm,_,he⟩ := step_factor hn hq
  obtain ⟨e,r,hr,hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.1.ne_one
  obtain ⟨I,hI,d,s,hd,hprod,ht⟩ := coordinates m hm
  have hn' : n = q^(e+1)*r := by rw [he,hw,pow_succ',mul_assoc]
  let c (u : U) := i u % q^(e+1)
  have hin : Function.Injective (fun u => (c u,s (i u))) := by
    intro x y heq
    obtain ⟨hc,hs⟩ := Prod.mk.inj heq
    have h₀ : i x ≡ i y [MOD r] :=
      ht 0 0 (i x) (i y) (fun j _ => congrFun hs j)
        _ (by rw [hw]; exact dvd_mul_left _ _) Nat.ModEq.rfl
    have hcop : (q^(e+1)).Coprime r := (hq.1.coprime_iff_not_dvd.mpr hr).pow_left _
    have h₁ : i x ≡ i y [MOD n] := by
      rw [hn']
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc,h₀⟩
    unfold Nat.ModEq at h₁
    rw [Nat.mod_eq_of_lt (h.1 x),Nat.mod_eq_of_lt (h.1 y)] at h₁
    exact h.2.1 h₁
  have hcross (x y : U) (hxy : c x ≠ c y) :
      ∃ j, s (i x) j = s (i y) j ∧ s (b x) j ≠ s (b y) j := by
    obtain ⟨a,ha,hi,hb⟩ := h.2.2 x y (fun e => hxy (congrArg c e))
    have hamb : a ∣ m := by
      rw [hw]
      by_contra h'
      rw [hn'] at ha
      obtain ⟨j,_,rfl⟩ := new_divisor hq.1 ha h'
      exact hxy (Nat.ModEq.of_dvd (dvd_mul_right _ _) hi)
    by_contra! hs
    exact hb (ht _ _ _ _ hs a hamb hi)
  have hu := WindowRank.solution I U d hd c (fun x => s (i x)) (fun x => s (b x)) hin hcross
  rw [hprod,← Nat.mul_div_cancel_left m hq.1.pos,← he] at hu
  exact hu

/-! ## A shifted mixed-radix construction -/

/-- The coordinate associated to x is constant on blocks of length q.
Inputs with a common first digit are separated by an appropriate divisor. -/
def Shift (n q : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ x, x < n → f (x/q) < n) ∧
  ∀ x y, x < n → y < n → x ≠ y → x ≡ y [MOD q] →
    ∃ d, d ∣ n ∧ x ≡ y [MOD d] ∧ ¬ f (x/q) ≡ f (y/q) [MOD d]

lemma shift_step (hq : 0 < q) (hp' : 0 < p) (hp : p ≤ q) {f : ℕ → ℕ} (h : Shift m p f) :
    Shift (q*m) q (fun i => i%p+q*f (i/p)) := by
  have div (x) (hx : x < q*m) : x/q < m := by
    rwa [Nat.div_lt_iff_lt_mul hq,mul_comm m q]
  constructor
  · intro x hx
    have hl := h.1 _ (div x hx)
    have h₁ := (Nat.mod_lt (x/q) hp').trans_le hp
    calc
      _ < q + q*f (x/q/p) := Nat.add_lt_add_right h₁ _
      _ = q * (f (x/q/p) + 1) := by ring
      _ ≤ q*m := Nat.mul_le_mul_left _ hl
  intro x y hx hy hxy hqxy
  have hu : x/q ≠ y/q := by
    intro e
    apply hxy
    have eq : x%q = y%q := hqxy
    exact (Nat.mod_add_div x q).symm.trans (by rw [eq,e,Nat.mod_add_div])
  by_cases e : x/q ≡ y/q [MOD p]
  · obtain ⟨d,hd,h₁,h₂⟩ := h.2 _ _ (div x hx) (div y hy) hu e
    refine ⟨q*d,Nat.mul_dvd_mul_left _ hd,?_,?_⟩
    · have h₀ : x%q ≡ y%q [MOD q*d] := by
        rw [show x%q = y%q from hqxy]
      simpa only [Nat.mod_add_div] using h₀.add (h₁.mul_left' q)
    · intro eq
      have he : x/q%p = y/q%p := e
      dsimp only at eq
      rw [he] at eq
      exact h₂ (Nat.ModEq.mul_left_cancel' hq.ne' (Nat.ModEq.add_left_cancel' _ eq))
  · refine ⟨q,dvd_mul_right _ _,hqxy,?_⟩
    intro eq
    have h₁ : x/q%p < q := (Nat.mod_lt _ hp').trans_le hp
    have h₂ : y/q%p < q := (Nat.mod_lt _ hp').trans_le hp
    unfold Nat.ModEq at eq
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at eq
    exact e eq

lemma shift_exists (hn : 2 ≤ n) (hq : Largest n q) : ∃ f, Shift n q f := by
  induction n using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    obtain ⟨m,hm,hlt,he⟩ := step_factor hn hq
    by_cases h₁ : m = 1
    · rw [h₁,mul_one] at he
      subst n
      refine ⟨fun _ => 0,fun _ _ => hq.1.pos,?_⟩
      intro x y hx hy hxy eq
      unfold Nat.ModEq at eq
      rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at eq
      exact (hxy eq).elim
    have h₂ : 2 ≤ m := by omega
    obtain ⟨p,hp⟩ := largest_exists h₂
    obtain ⟨f,hf⟩ := ih m hlt h₂ hp
    have hl : p ≤ q := hq.2.2 p hp.1 (hp.2.1.trans (by rw [he]; exact dvd_mul_left _ _))
    rw [he]
    exact ⟨_,shift_step hq.1.pos hp.1.pos hl hf⟩

lemma maximum_rows (hN : n ≠ 0) (hq : Largest n q) :
    ∃ i b : Fin (n/q) → ℕ, Avoids n i b := by
  have hn := hq.1.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hq.2.1)
  obtain ⟨f,hf⟩ := shift_exists hn hq
  let i (u : Fin (n/q)) := q*u.val
  have hi (u : Fin (n/q)) : i u < n := by
    have e := Nat.mul_lt_mul_of_pos_left u.isLt hq.1.pos
    rwa [Nat.mul_div_cancel' hq.2.1] at e
  have hin : Function.Injective i :=
    fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left hq.1.pos h)
  refine ⟨i,fun u => f (i u/q),hi,hin,?_⟩
  intro u v h
  exact hf.2 _ _ (hi u) (hi v) (fun e => h (hin e)) (by simp [i,Nat.ModEq])

/-! ## Circular windows at arbitrary observations -/

variable [NeZero n] {z : Vec n} {b : Load n} {ε : ℚ}
  {i j : ZMod n} {T L : ℕ} [NeZero T]

lemma quotient_test (hd : d ∣ n) (i j : ZMod n) :
    i.val ≡ j.val [MOD d] ↔ d ∣ (i-j).val := by
  have hc (a : ZMod n) : (a.val:ZMod d) = ZMod.castHom hd (ZMod d) a := by
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_zero_iff,
    hc,hc,hc,map_sub,sub_eq_zero]

lemma signed_test (hd : d ∣ n) (x y : ℤ) :
    (x:ZMod n).val ≡ (y:ZMod n).val [MOD d] ↔ (d:ℤ) ∣ x-y := by
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,
    sub_eq_zero]
  have h (a : ℤ) : ((a:ZMod n).val:ZMod d) = (a:ZMod d) := by
    calc
      _ = ZMod.castHom hd (ZMod d) (a:ZMod n) := by rw [ZMod.castHom_apply,ZMod.cast_eq_val]
      _ = _ := by rw [map_intCast]
  rw [h,h]

lemma separated_drops (hs : Separated b z ε) (hij : i ≠ j)
    (t : ℤ) (ht : (n.gcd (i-j).val:ℤ) ∣ t) :
    (n:ℚ)*(1-2*ε) ≤ |(n:ℚ)*(res z b i-res z b j) - t| := by
  obtain ⟨c,hc⟩ := ht
  let a : ZMod n := (i-j)⁻¹ * (-(c:ZMod n))
  have hcast : ((((i.val:ℤ)-j.val)*a.val + t : ℤ):ZMod n) = 0 := by
    rw [hc]
    push_cast
    simp only [ZMod.natCast_zmod_val,a,← mul_assoc,ZMod.mul_inv_eq_gcd]
    rw [Nat.gcd_comm,mul_neg,neg_add_cancel]
  let f := (phase b z a i - phase b z a j) - (res z b i-res z b j) + (t:ℚ)/n
  have hf : (n:ℚ)*f = (((i.val:ℤ)-j.val)*a.val + t : ℤ) := by
    unfold f phase res
    push_cast
    field_simp [size_ne n]
    ring
  obtain ⟨k,hk⟩ := div_int hf hcast
  have eq : (n:ℚ)*(res z b i-res z b j) - t =
      (n:ℚ) * (phase b z a i - phase b z a j - k) := by
    rw [← hk]
    unfold f
    field_simp [size_ne n]
    ring
  rw [eq,abs_mul,abs_of_pos (size_pos n)]
  exact mul_le_mul_of_nonneg_left (hs a i j hij k) (size_pos n).le

def window (V : Vec n) (L : ℕ) (w : ZMod T) : Finset (ZMod n) :=
  univ.filter fun i => ((⌊V i⌋:ZMod T) - w).val < L

lemma window_lift (V : Vec n) (L : ℕ) (w : ZMod T)
    (hi : i ∈ window V L w) :
    ∃ c : ℤ, 0 ≤ V i - (T:ℚ)*c - w.val ∧ V i - (T:ℚ)*c - w.val < L := by
  let k := ((⌊V i⌋:ZMod T) - w).val
  have hk : k < L := (mem_filter.mp hi).2
  have hd : (T:ℤ) ∣ ⌊V i⌋-w.val-k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold k
    push_cast
    simp
  obtain ⟨c,hc⟩ := hd
  have he : (⌊V i⌋:ℚ) - w.val - k = (T:ℚ)*c := by exact_mod_cast hc
  have hu : (k:ℚ)+1 ≤ L := by exact_mod_cast hk
  exact ⟨c,by linarith only [Int.floor_le (V i),he,Nat.cast_nonneg (α:=ℚ) k],
    by linarith only [Int.lt_floor_add_one (V i),he,hu]⟩

def scaledData (T : ℕ) (b : Load n) (z : Vec n) : Vec n :=
  fun i => (T:ℚ)*n*res z b i

lemma window_capacity (hq : Largest n q) (hs : Separated b z ε)
    (hL : (T:ℚ)*n*(1-2*ε) = L) (w : ZMod T) :
    (window (scaledData T b z) L w).card ≤ n/q := by
  let V := scaledData T b z
  let A := window V L w
  have hl (i : A) := window_lift V L w i.property
  choose c hc using hl
  let X (i : A) := i.val.val
  let Y (i : A) := (c i : ZMod n).val
  have ht : Avoids n X Y := by
    refine ⟨fun i => i.val.val_lt,fun i j h => Subtype.ext (ZMod.val_injective _ h),?_⟩
    intro i j hij
    let d := n.gcd (i.val-j.val).val
    have hd : d ∣ n := Nat.gcd_dvd_left _ _
    refine ⟨d,hd,(quotient_test hd i.val j.val).mpr (Nat.gcd_dvd_right _ _),?_⟩
    intro eq
    have hdiv := (signed_test hd (c i) (c j)).mp eq
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have h := mul_le_mul_of_nonneg_left (separated_drops hs hne _ hdiv) (size_pos T).le
    rw [← abs_of_pos (size_pos T),← abs_mul] at h
    rw [abs_of_pos (size_pos T),← mul_assoc,hL] at h
    push_cast at h
    have e₁ := hc i
    have e₂ := hc j
    unfold V scaledData at e₁ e₂
    apply h.not_gt
    rw [abs_lt]
    constructor <;> linarith only [e₁.1,e₁.2,e₂.1,e₂.2]
  simpa only [Fintype.card_coe] using capacity (NeZero.ne n) hq ht

lemma low_count (hL : L ≤ T) :
    (univ.filter fun i : ZMod T => i.val < L).card = L := by
  have hset : (univ.filter fun i : ZMod T => i.val < L) =
      (range L).image (fun j : ℕ => (j:ZMod T)) := by
    ext j
    constructor
    · intro h
      exact mem_image.mpr ⟨j.val,mem_range.mpr (mem_filter.mp h).2,
        ZMod.natCast_zmod_val j⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hu := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_univ _,by rwa [ZMod.val_natCast_of_lt (hu.trans_le hL)]⟩
  have hin : Set.InjOn (fun j : ℕ => (j:ZMod T)) ↑(range L) := by
    intro i hi j hj e
    have h := congrArg ZMod.val e
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hL),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hL)] using h
  rw [hset,card_image_of_injOn hin,card_range]

lemma window_sum (V : Vec n) (hL : L ≤ T) :
    (∑ w : ZMod T, (window V L w).card) = n * L := by
  have hs (i : ZMod n) :
      (∑ w : ZMod T, if ((⌊V i⌋:ZMod T)-w).val < L then 1 else 0) = L := by
    have ht := (Equiv.subLeft (⌊V i⌋:ZMod T)).sum_comp
      (fun w : ZMod T => if w.val < L then (1:ℕ) else 0)
    simp only [Equiv.subLeft_apply] at ht
    rw [ht,sum_boole,low_count hL,Nat.cast_id]
  calc
    _ = ∑ w : ZMod T, ∑ i : ZMod n,
        if ((⌊V i⌋:ZMod T)-w).val < L then 1 else 0 := by simp [window]
    _ = _ := by rw [sum_comm,sum_const_nat (fun i _ => hs i),card_univ,ZMod.card]

lemma window_bound (hq : Largest n q) (hs : Separated b z ε)
    (hL : (T:ℚ)*n*(1-2*ε) = L) (hLT : L ≤ T) : (n:ℚ)*q*(1-2*ε) ≤ 1 := by
  have hm := sum_le_sum (s:=univ) (fun w _ => window_capacity hq hs hL (w:ZMod T))
  rw [window_sum _ hLT,sum_const,card_univ,ZMod.card,smul_eq_mul] at hm
  have hf : q * L ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero (NeZero.ne n))
    calc
      _ = (n*L)*q := by ring
      _ ≤ (T*(n/q))*q := Nat.mul_le_mul_right _ hm
      _ = n*T := by rw [mul_assoc,Nat.div_mul_cancel hq.2.1,mul_comm]
  have hf' : (q:ℚ)*L ≤ T := by exact_mod_cast hf
  apply le_of_mul_le_mul_left _ (size_pos T)
  rw [← hL] at hf'
  linarith only [hf']

lemma precision (hn : 3 ≤ n) (hq : Largest n q) (he : ε < 1/2)
    (hs : Separated b z ε) : (n:ℚ)*q*(1-2*ε) ≤ 1 := by
  let D := (n:ℚ)*(1-2*ε)
  have hd : 0 < D := mul_pos (size_pos n) (by linarith only [he])
  have hu : D ≤ 1 := by
    have hp : (1:ℚ) ≤ n.minFac := by
      exact_mod_cast (Nat.minFac_prime (n:=n) (by omega)).one_lt.le
    have hh := mul_le_mul_of_nonneg_left hp hd.le
    unfold D at *
    linarith only [hh,precision_obstruction hn hs]
  have hT : NeZero D.den := ⟨D.den_pos.ne'⟩
  have hp : (0:ℚ) < D.den := by exact_mod_cast D.den_pos
  have hn' : 0 < D.num := by
    have hh : 0 < (D.num:ℚ)/D.den := by rwa [Rat.num_div_den]
    exact_mod_cast (div_pos_iff_of_pos_right hp).mp hh
  have hL : (D.den:ℚ)*n*(1-2*ε) = D.num.toNat := by
    rw [mul_assoc,← Int.cast_natCast (R:=ℚ) D.num.toNat,Int.toNat_of_nonneg hn'.le]
    change (D.den:ℚ)*D = D.num
    exact (mul_comm _ _).trans ((div_eq_iff hp.ne').mp (Rat.num_div_den D)).symm
  have hLT : D.num.toNat ≤ D.den := by
    exact_mod_cast (show (D.num.toNat:ℚ) ≤ D.den by
      rw [← hL,mul_assoc]; exact mul_le_of_le_one_right hp.le hu)
  exact window_bound hq hs hL hLT

lemma needed (hn : 3 ≤ n) (hq : Largest n q) (he : ε < 1/2)
    (K : ℕ) (h : Saturates n K ε) : (n:ℚ)*q*(1-2*ε) ≤ 1 := by
  obtain ⟨z,hz⟩ := h
  have hk := mass_obstruction hn he hz
  exact precision hn hq he (forced_sep hn he (reserve_mass hk) hz)

/-! ## Attaining the angular spacing -/

variable {f : ℕ → ℕ} {K : ℕ}

/-- The residue of the input modulo q is the fractional part of the
scaled drift, and the shifted word supplies its integer part. -/
def drift (n q : ℕ) (f : ℕ → ℕ) (i : ZMod n) : ℚ :=
  ((f (i.val/q):ℚ) + ((i.val%q:ℕ):ℚ)/q) / n

def data (b : Load n) (q : ℕ) (f : ℕ → ℕ) : Vec n :=
  fun i => scan b i - drift n q f i

lemma data_res (b : Load n) (q : ℕ) (f : ℕ → ℕ) :
    res (data b q f) b = drift n q f := by
  funext i
  simp [res,data]

lemma unique_residue (hq : 0 < q) (hf : Shift n q f) (hij : i ≠ j)
    (a : ZMod n) (t : ℤ) :
    ((i.val%q:ℕ):ℤ) - ((j.val%q:ℕ):ℤ) +
      (q:ℤ) * ((f (i.val/q):ℤ) - f (j.val/q) +
        ((i.val:ℤ)-j.val)*a.val - (n:ℤ)*t) ≠ 0 := by
  intro he
  let c : ℤ := (f (i.val/q):ℤ) - f (j.val/q) + ((i.val:ℤ)-j.val)*a.val - (n:ℤ)*t
  have hd : i.val%q ≡ j.val%q [MOD q] := by
    apply Nat.modEq_iff_dvd.mpr
    exact ⟨c,by unfold c; linarith only [he]⟩
  unfold Nat.ModEq at hd
  rw [Nat.mod_mod,Nat.mod_mod] at hd
  obtain ⟨d,hn,h₁,h₂⟩ := hf.2 _ _ i.val_lt j.val_lt
    (fun h => hij (ZMod.val_injective _ h)) hd
  rw [hd,sub_self,zero_add] at he
  have hz := (mul_eq_zero.mp he).resolve_left
    (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
  apply h₂
  apply Nat.modEq_iff_dvd.mpr
  have hs := Nat.modEq_iff_dvd.mp h₁.symm
  have ht : (d:ℤ) ∣ n := by exact_mod_cast hn
  rw [show (f (j.val/q):ℤ)-f (i.val/q) = ((i.val:ℤ)-j.val)*a.val -
    (n:ℤ)*t by linarith only [hz]]
  exact dvd_sub (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_left ht _)

lemma drift_separated (b : Load n) (hq : 0 < q) (hf : Shift n q f)
    (he : (n:ℚ)*q*(1-2*ε) ≤ 1) : Separated b (data b q f) ε := by
  intro a i j hij t
  let c := ((i.val%q:ℕ):ℤ) - ((j.val%q:ℕ):ℤ) +
      (q:ℤ) * ((f (i.val/q):ℤ) - f (j.val/q) +
        ((i.val:ℤ)-j.val)*a.val - (n:ℤ)*t)
  have hc : 1 ≤ |c| := Int.one_le_abs (unique_residue hq hf hij a t)
  have hp : 0 < (n:ℚ)*q := mul_pos (size_pos n) (by exact_mod_cast hq)
  apply le_of_mul_le_mul_left _ hp
  apply he.trans
  rw [← abs_of_pos hp,← abs_mul]
  have eq : (n:ℚ)*q * ((phase b (data b q f) a i - phase b (data b q f) a j) - t) = c := by
    unfold phase data drift c
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    field_simp [size_ne n]
    ring
  rw [eq,← Int.cast_abs]
  exact_mod_cast hc

lemma drift_range (hq : 0 < q) (hf : Shift n q f) (i : ZMod n) :
    0 ≤ drift n q f i ∧ drift n q f i < 1 := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have h₁ : (f (i.val/q):ℚ)+1 ≤ n := by exact_mod_cast hf.1 _ i.val_lt
  have h₂ : ((i.val%q:ℕ):ℚ) / q < 1 := by
    rw [div_lt_iff₀ hq',one_mul]
    exact_mod_cast Nat.mod_lt _ hq
  unfold drift
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (size_pos n),one_mul]
  linarith only [h₁,h₂]

/-! ## The cost of the jumps -/

def price (F : ZMod n → ℤ) : Load n :=
  fun i => 1 + (if F i < -1 then 1 else 0) + (if -1 < F (i-1) then 1 else 0)

lemma price_total (F : ZMod n → ℤ) :
    units (price F) = n + (univ.filter fun i => F i ≠ -1).card := by
  have hs : (∑ i : ZMod n, if -1 < F (i-1) then (1:ℕ) else 0) =
      ∑ i : ZMod n, if -1 < F i then 1 else 0 :=
    (Equiv.subRight 1).sum_comp (fun i => if -1 < F i then (1:ℕ) else 0)
  have he (i) : (if F i < -1 then (1:ℕ) else 0) + (if -1 < F i then 1 else 0) =
      (if F i ≠ -1 then 1 else 0) := by split_ifs <;> omega
  unfold units price
  rw [sum_add_distrib,sum_add_distrib,hs,add_assoc,← sum_add_distrib]
  simp_rw [he]
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one,sum_boole,Nat.cast_id]

lemma drift_edges (hq : 0 < q) (hf : Shift n q f) (i : ZMod n) :
    -(n:ℤ) ≤ edgeFloor (drift n q f) i ∧ edgeFloor (drift n q f) i < n := by
  obtain ⟨hi,hi'⟩ := drift_range hq hf i
  obtain ⟨hj,hj'⟩ := drift_range hq hf (i+1)
  unfold edgeFloor
  rw [Int.le_floor,Int.floor_lt,Int.cast_natCast,Int.cast_neg,Int.cast_natCast]
  constructor
  · simpa using mul_le_mul_of_nonneg_left
      (show -1 ≤ drift n q f i - drift n q f (i+1) by linarith only [hi,hj'])
      (size_pos n).le
  · simpa using mul_lt_mul_of_pos_left
      (show drift n q f i - drift n q f (i+1) < 1 by linarith only [hi',hj])
      (size_pos n)

lemma price_enough (hq : 0 < q) (hf : Shift n q f)
    (hb : ∀ i, price (edgeFloor (drift n q f)) i ≤ b i) :
    Affordable b (data b q f) := by
  change ∀ i, (n:ℤ) ≤ (n:ℤ)*b i + edgeFloor (res (data b q f) b) i -
    edgeFloor (res (data b q f) b) (i-1)
  rw [data_res]
  intro i
  have hl : (n:ℤ)*price (edgeFloor (drift n q f)) i ≤ (n:ℤ)*b i := by
    exact_mod_cast (Nat.mul_le_mul_left n (hb i))
  have h₁ := drift_edges hq hf i
  have h₂ := drift_edges hq hf (i-1)
  unfold price at hl
  split_ifs at hl <;> push_cast at hl <;> omega

lemma jump_count (F : ZMod n → ℤ) (w : ℕ)
    (h : ∀ i : ZMod n, ¬ w ∣ i.val+1 → F i = -1) :
    units (price F) ≤ n+n/w := by
  rw [price_total,← Nat.card_multiples]
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn ZMod.val
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.val_lt,
      Classical.byContradiction fun hd => (mem_filter.mp hi).2 (h i hd)⟩
  · exact (ZMod.val_injective n).injOn

lemma ordinary_edge (hq : 0 < q) (i : ZMod n) (h : i.val+1 < n)
    (hr : f ((i.val+1)/q)*q + (i.val+1)%q = f (i.val/q)*q + i.val%q + 1) :
    edgeFloor (drift n q f) i = -1 := by
  have e : (i+1).val = i.val+1 := by
    rw [show i+1=((i.val+1:ℕ):ZMod n) by simp,ZMod.val_natCast_of_lt h]
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hh : (n:ℚ) * (drift n q f i - drift n q f (i+1)) = -1/(q:ℚ) := by
    have h₁ : (f ((i.val+1)/q):ℚ)*q + (((i.val+1)%q:ℕ):ℚ) =
        (f (i.val/q):ℚ)*q + ((i.val%q:ℕ):ℚ) + 1 := by exact_mod_cast hr
    unfold drift
    rw [e]
    field_simp [size_ne n]
    linarith only [h₁]
  unfold edgeFloor
  rw [hh,Int.floor_eq_iff,Int.cast_neg,Int.cast_one,le_div_iff₀ hq',div_lt_iff₀ hq']
  have h₁ : (1:ℚ) ≤ q := by exact_mod_cast hq
  constructor <;> linarith only [h₁]

lemma price_bound (hq : Largest n q) (f : ℕ → ℕ) :
    units (price (edgeFloor (drift n q f))) ≤ n+n/q := by
  apply jump_count
  intro i hi
  have h : i.val+1 < n := lt_of_le_of_ne i.val_lt (fun e => hi (by rw [e]; exact hq.2.1))
  apply ordinary_edge hq.1.pos i h
  have hd := Nat.succ_div_of_not_dvd hi
  have he := Nat.mod_add_div (i.val+1) q
  rw [hd] at he ⊢
  have := Nat.mod_add_div i.val q
  omega

lemma launch (hn : 3 ≤ n) (hq : Largest n q) (h₀ : 0 ≤ ε) (he : ε < 1/2)
    (hr : (n:ℚ)*q*(1-2*ε) ≤ 1) (hf : Shift n q f)
    (hk : units (price (edgeFloor (drift n q f))) ≤ K) : Saturates n K ε := by
  let c := price (edgeFloor (drift n q f))
  let b : Load n := fun i => c i + if i = 0 then K-units c else 0
  have hb : units b = K := by
    have h : units b = units c + (K-units c) := by
      simp only [units,b,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [h,Nat.add_sub_of_le hk]
  have hfee : ∀ i, c i ≤ b i := fun i => Nat.le_add_right _ _
  exact ⟨data b q f,sufficient hn he h₀ hb (drift_separated b hq.1.pos hf hr)
    (price_enough hq.1.pos hf hfee)⟩

lemma threshold (hn : 3 ≤ n) (hq : Largest n q) (h₀ : 0 ≤ ε) (he : ε < 1/2)
    (hk : n+n/q ≤ K) : Saturates n K ε ↔ (n:ℚ)*q*(1-2*ε) ≤ 1 := by
  refine ⟨needed hn hq he K,fun hr => ?_⟩
  obtain ⟨f,hf⟩ := shift_exists (by omega) hq
  exact launch hn hq h₀ he hr hf ((price_bound hq f).trans hk)

theorem solution : ScanWindowTarget := by
  refine ⟨fun _ hn => largest_exists hn,?_⟩
  intro n _ q hq
  exact ⟨fun _ _ _ _ h => capacity (NeZero.ne n) hq h,maximum_rows (NeZero.ne n) hq,
    fun hn _ h₀ he => ⟨fun _ _ hs => precision hn hq he hs,
      needed hn hq he,fun _ hk => threshold hn hq h₀ he hk⟩⟩

end ScanWindow
