module

public import ScanCubic.Target
public import CriticalScan.Proof
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

@[expose] public section

namespace ScanCubic
open Finset OutletScan CriticalScan AddChar ZMod
open scoped ComplexConjugate

variable {n N B K D : ℕ} [NeZero n] [NeZero N] {z : Vec n} {ε : ℚ}
  {x y b : Load n} {k a : ZMod n}

set_option maxHeartbeats 1200000

/-! ## Finite character estimates -/

lemma char_norm (i : ZMod n) : ‖stdAddChar i‖ = 1 := Circle.norm_coe _

lemma char_neg (i : ZMod n) : conj (stdAddChar i) = stdAddChar (-i) := by
  rw [stdAddChar_apply,stdAddChar_apply,map_neg_eq_inv,Circle.coe_inv_eq_conj]

lemma orth (t : ZMod n) :
    ∑ i : ZMod n, stdAddChar (t*i) = if t=0 then (n:ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h,map_zero_eq_one,ZMod.card,nsmul_eq_mul]
  · rw [ite_eq_right h]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)

lemma cnorm (u : ℂ) : ((‖u‖^2:ℝ):ℂ) = u * conj u := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

variable {α : Type}

/-- The same formula covers ordinary Parseval and repeated frequencies. -/
lemma frame (s : Finset α) (g : α → ZMod n) (u : α → ℂ) :
    ((∑ t : ZMod n, ‖∑ i ∈ s, u i * stdAddChar (g i*t)‖^2 : ℝ):ℂ) =
      (n:ℂ)*∑ i ∈ s, ∑ j ∈ s, if g i = g j then u i * conj (u j) else 0 := by
  have step (t : ZMod n) :
      ((‖∑ i ∈ s, u i * stdAddChar (g i*t)‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, u i * conj (u j) * stdAddChar ((g i-g j)*t) := by
    rw [cnorm,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul (starRingEnd ℂ),char_neg,sub_mul,sub_eq_add_neg,map_add_eq_mul]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [step]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,orth]
  simp only [sub_eq_zero]
  split <;> ring

lemma parseval (s : Finset α) (g : α → ZMod n) (u : α → ℂ)
    (hg : Set.InjOn g ↑s) :
    (∑ t : ZMod n, ‖∑ i ∈ s, u i * stdAddChar (g i*t)‖^2) =
      (n:ℝ)*∑ i ∈ s, ‖u i‖^2 := by
  classical
  apply Complex.ofReal_injective
  rw [frame,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi,ite_eq_left (rfl : g i = g i),cnorm]
  intro j hj hji
  exact ite_eq_right (fun he => hji (hg hj hi he.symm))

noncomputable def wave (f : ZMod n → ZMod n) (a k : ZMod n) : ℂ :=
  ∑ i, stdAddChar ((f i + a*i)*k)

lemma wave_energy (f : ZMod n → ZMod n) (k : ZMod n) :
    (∑ a, ‖wave f a k‖^2) ≤ (n:ℝ)^2 * n.gcd k.val := by
  let u (i : ZMod n) := stdAddChar (f i*k)
  let g (i : ZMod n) := i*k
  have ew (a : ZMod n) : wave f a k = ∑ i, u i * stdAddChar (g i*a) := by
    apply sum_congr rfl
    intro i _
    unfold u g
    rw [← map_add_eq_mul]
    congr 1
    ring
  simp_rw [ew]
  have hi (i : ZMod n) :
      ‖∑ j, if g i = g j then u i * conj (u j) else 0‖ ≤ (n.gcd k.val:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hcard := fiber_count k (t:=g i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    simp only [apply_ite norm,norm_zero,norm_mul,RCLike.norm_conj,u,char_norm,one_mul,
      sum_boole]
    simpa only [fiber,g,eq_comm] using (show (((fiber k (g i)).card:ℝ)) ≤ n.gcd k.val
      by rw [hcard])
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ t, ‖∑ i, u i * stdAddChar (g i*t)‖^2 by positivity),
    ← Complex.norm_real,frame,norm_mul,Complex.norm_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hi i) (Nat.cast_nonneg _))
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-! The order of a nontrivial frequency caps the interval sum. -/

noncomputable def box (B : ℕ) (k : ZMod n) : ℂ :=
  ∑ i ∈ range B, stdAddChar ((i:ZMod n)*k)

lemma box_add (b c : ℕ) (k : ZMod n) :
    box (b+c) k = box b k + stdAddChar ((b:ZMod n)*k) * box c k := by
  simp only [box,sum_range_add,Nat.cast_add,add_mul,map_add_eq_mul,mul_sum]

lemma box_bound (B : ℕ) (k : ZMod n) : ‖box B k‖ ≤ B := by
  apply (norm_sum_le _ _).trans
  simp

lemma box_neg (B : ℕ) (k : ZMod n) : ‖box B (-k)‖ = ‖box B k‖ := by
  rw [← Complex.norm_conj (box B k)]
  simp only [box,map_sum,char_neg,mul_neg]

lemma period_formula (k : ZMod n) : addOrderOf k = n / n.gcd k.val := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe k.val (NeZero.ne n)

lemma period_mul (k : ZMod n) : addOrderOf k * n.gcd k.val = n := by
  rw [period_formula,Nat.div_mul_cancel (Nat.gcd_dvd_left n k.val)]

lemma box_period (hk : k ≠ 0) : box (addOrderOf k) k = 0 := by
  let q := addOrderOf k
  have hq : (q:ZMod n)*k = 0 := by
    rw [← nsmul_eq_mul]
    exact addOrderOf_nsmul_eq_zero _
  have h₁ : box 1 k = 1 := by simp [box,map_zero_eq_one]
  have ht := box_add q 1 k
  rw [add_comm q,box_add 1 q,hq,h₁,Nat.cast_one,one_mul,map_zero_eq_one] at ht
  have hn : stdAddChar k - 1 ≠ 0 := by
    intro h
    apply hk
    apply injective_stdAddChar
    rw [map_zero_eq_one]
    exact sub_eq_zero.mp h
  exact (mul_eq_zero.mp (show (stdAddChar k-1)*box q k = 0 by
    linear_combination ht)).resolve_left hn

lemma box_rem (hk : k ≠ 0) (B : ℕ) :
    box B k = box (B % addOrderOf k) k := by
  let q := addOrderOf k
  have h (m : ℕ) : box (q*m) k = 0 := by
    induction m with
    | zero => simp [box]
    | succ m ih =>
      rw [Nat.mul_succ,box_add,ih,show box q k = 0 from box_period hk]
      ring
  calc
    box B k = box (B % q + q*(B/q)) k := by rw [Nat.mod_add_div]
    _ = box (B % q) k := by rw [box_add,h,mul_zero,add_zero]

lemma box_frequency (hk : k ≠ 0) (B : ℕ) :
    2 * ‖box B k‖ * n.gcd k.val ≤ (n:ℝ) := by
  let q := addOrderOf k
  let r := B%q
  have hr : r ≤ q := (Nat.mod_lt _ (addOrderOf_pos _)).le
  have h : box r k + stdAddChar ((r:ZMod n)*k) * box (q-r) k = 0 := by
    rw [← box_add,Nat.add_sub_of_le hr]
    exact box_period hk
  have h₁ := box_bound r k
  have h₂ : ‖box r k‖ ≤ ((q:ℝ)-r) := by
    rw [eq_neg_of_add_eq_zero_left h,norm_neg,norm_mul,char_norm,one_mul]
    simpa only [Nat.cast_sub hr] using box_bound (q-r) k
  rw [box_rem hk]
  have hh : 2 * ‖box r k‖ ≤ (q:ℝ) := by linarith only [h₁,h₂]
  apply le_trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  exact_mod_cast (period_mul k).le

lemma box_energy (hB : B ≤ n) :
    (∑ k : ZMod n, ‖box B k‖^2) = (n:ℝ)*B := by
  have hin : Set.InjOn (fun j : ℕ => (j:ZMod n)) ↑(range B) := by
    intro i hi j hj e
    have hv := congrArg ZMod.val e
    simpa only [val_natCast_of_lt ((mem_range.mp hi).trans_le hB),
      val_natCast_of_lt ((mem_range.mp hj).trans_le hB)] using hv
  simpa [box] using parseval (range B) (fun i => (i:ZMod n)) (fun _ => 1) hin

/-! ## Count missed strips by a smoothed second moment -/

noncomputable def amplified (f : ZMod n → ZMod n) (B : ℕ) (a k : ZMod n) : ℂ :=
  wave f a k * box B k * box B (-k)

noncomputable def pulse (f : ZMod n → ZMod n) (B : ℕ) (a t : ZMod n) : ℂ :=
  ∑ k ∈ univ.erase 0, amplified f B a k * stdAddChar ((-k)*t)

lemma pulse_miss (f : ZMod n → ZMod n) (t : ZMod n) (h : (a,t) ∈ missed f B) :
    pulse f B a t = -(n:ℂ) * B^2 := by
  have hzero (i : ZMod n) (s : ℕ) (hs : s ∈ range B) (u : ℕ) (hu : u ∈ range B) :
      ∑ k : ZMod n, stdAddChar ((f i+a*i)*k) * stdAddChar ((s:ZMod n)*k) *
        stdAddChar ((u:ZMod n)*(-k)) * stdAddChar ((-k)*t) = 0 := by
    have he : f i+a*i+(s:ZMod n)-(u:ZMod n)-t ≠ 0 := by
      intro he
      apply (mem_filter.mp h).2 i ⟨u,mem_range.mp hu⟩ ⟨s,mem_range.mp hs⟩
      change f i + a*i = t + (u:ZMod n) - (s:ZMod n)
      linear_combination he
    refine Eq.trans (b:=∑ k : ZMod n,
      stdAddChar ((f i+a*i+(s:ZMod n)-(u:ZMod n)-t)*k)) ?_ (by rw [orth,ite_eq_right he])
    apply sum_congr rfl
    intro k _
    rw [← map_add_eq_mul,← map_add_eq_mul,← map_add_eq_mul]
    congr 1
    ring
  have ht : ∑ k : ZMod n, amplified f B a k * stdAddChar ((-k)*t) = 0 := by
    simp only [amplified,wave,box,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro u hu
    rw [sum_comm]
    apply sum_eq_zero
    intro s hs
    rw [sum_comm]
    exact sum_eq_zero (fun i _ => hzero i s hs u hu)
  rw [← add_sum_erase _ _ (mem_univ 0)] at ht
  have hz : amplified f B a 0 * stdAddChar ((-0)*t) = (n:ℂ)*B^2 := by
    simp [amplified,wave,box,map_zero_eq_one,ZMod.card,pow_two,mul_assoc]
  rw [hz] at ht
  exact (eq_neg_of_add_eq_zero_right ht).trans (neg_mul _ _).symm

lemma amplified_energy (f : ZMod n → ZMod n) (B : ℕ) (hk : k ≠ 0) :
    2 * (∑ a, ‖amplified f B a k‖^2) ≤ (n:ℝ)^3 * B * ‖box B k‖^2 := by
  have hs : (∑ a, ‖amplified f B a k‖^2) =
      (∑ a, ‖wave f a k‖^2) * ‖box B k‖^2 * ‖box B k‖^2 := by
    simp only [amplified,norm_mul,mul_pow,box_neg,sum_mul]
  have h := mul_le_mul (box_frequency hk B) (box_bound B k) (norm_nonneg _) (Nat.cast_nonneg _)
  rw [hs]
  calc
    _ ≤ 2 * ((n:ℝ)^2 * n.gcd k.val * ‖box B k‖^2 * ‖box B k‖^2) := by
      gcongr
      exact wave_energy f k
    _ = (n:ℝ)^2 * ‖box B k‖^2 * (2 * ‖box B k‖ * n.gcd k.val * ‖box B k‖) := by ring
    _ ≤ (n:ℝ)^2 * ‖box B k‖^2 * ((n:ℝ)*B) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma pulse_energy (f : ZMod n → ZMod n) (hB : B ≤ n) :
    2 * (∑ p : ZMod n × ZMod n, ‖pulse f B p.1 p.2‖^2) ≤ (n:ℝ)^5 * B^2 := by
  let U : Finset (ZMod n) := univ.erase 0
  have he (a : ZMod n) :
      (∑ t, ‖pulse f B a t‖^2) = (n:ℝ) * ∑ k ∈ U, ‖amplified f B a k‖^2 :=
    parseval U (fun k => -k) (amplified f B a) (fun _ _ _ _ h => neg_injective h)
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  rw [← mul_sum,sum_comm,mul_left_comm]
  have h := sum_le_sum (s:=U)
    (fun k hk => amplified_energy f B (mem_erase.mp hk).1)
  have hs : (∑ k ∈ U, ‖box B k‖^2) ≤ (n:ℝ)*B := by
    rw [← box_energy hB]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  simp only [← mul_sum] at h
  apply le_trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hs (by positivity))) (Nat.cast_nonneg n))
  exact le_of_eq (by ring)

lemma strip_bound (f : ZMod n → ZMod n) (h₀ : 0 < B) (hB : B ≤ n) :
    2 * (missed f B).card * B^2 ≤ n^3 := by
  have ht : (∑ p ∈ missed f B, ‖pulse f B p.1 p.2‖^2) =
      ((missed f B).card:ℝ) * ((n:ℝ)*B^2)^2 := by
    calc
      _ = ∑ _p ∈ missed f B, ((n:ℝ)*B^2)^2 := by
        apply sum_congr rfl
        rintro ⟨a,t⟩ h
        rw [pulse_miss f t h,norm_mul,norm_neg,norm_pow,Complex.norm_natCast,
          Complex.norm_natCast]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hu : (∑ p ∈ missed f B, ‖pulse f B p.1 p.2‖^2) ≤
      ∑ p : ZMod n × ZMod n, ‖pulse f B p.1 p.2‖^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [ht] at hu
  have h := (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
    (pulse_energy f hB)
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : 0 < (n:ℝ)^2 * B^2 := by positivity
  have h' : 2 * ((missed f B).card:ℝ) * B^2 ≤ (n:ℝ)^3 := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [h]
  exact_mod_cast h'

/-! ## Lift arbitrary rational data to a finite cyclic graph -/

variable {L : ℕ}

/-- The expanded modulus clears all residual denominators and puts the
uncovered fraction of the circle on an exact grid of length 3B. -/
structure Scale (n N L B : ℕ) [NeZero n] [NeZero N]
    (b : Load n) (z : Vec n) (ε : ℚ) (u : ZMod n → ℤ) : Prop where
  expand : N = n*L
  pos : 0 < L
  wide : 0 < B
  width : (N:ℚ)*(1-2*ε) = 3*B
  integral : ∀ i, (N:ℚ)*res z b i = u i

lemma scale_exists (b : Load n) (z : Vec n) (he : ε < 1/2) :
    ∃ (N : ℕ) (_h : NeZero N) (L B : ℕ) (u : ZMod n → ℤ), Scale n N L B b z ε u := by
  let r := res z b
  let d := 1-2*ε
  have hd : 0 < d := by unfold d; linarith only [he]
  let P := ∏ i, (r i).den
  have hP : 0 < P := prod_pos (fun i _ => Rat.den_pos _)
  let L := (3*P)*d.den
  let N := n*L
  have hL : 0 < L := Nat.mul_pos (by omega) d.den_pos
  have hN : 0 < N := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n)) hL
  have hden (i : ZMod n) : (r i).den ∣ N :=
    (dvd_prod_of_mem (fun j => (r j).den) (mem_univ i)).trans
      ((dvd_mul_left P 3).trans ((dvd_mul_right (3*P) d.den).trans
        (dvd_mul_left L n)))
  have haux (i : ZMod n) : ∃ t : ℤ, (N:ℚ)*r i = t := by
    obtain ⟨c,hc⟩ := hden i
    refine ⟨c * (r i).num,?_⟩
    calc
      _ = ((r i).den:ℚ)*c*((r i).num / ((r i).den:ℚ)) := by
        rw [Rat.num_div_den,← Nat.cast_mul,← hc]
      _ = _ := by
        push_cast
        field_simp [(r i).den_pos.ne']
  choose u hu using haux
  have hp : 0 < d.num := by
    have hs : 0 < (d.num:ℚ) / d.den := by rwa [Rat.num_div_den]
    have h' : 0 < (d.num:ℚ) := (div_pos_iff_of_pos_right
      (by exact_mod_cast d.den_pos : (0:ℚ) < d.den)).mp hs
    exact_mod_cast h'
  let B := n*P*d.num.toNat
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n)) hP) (by omega)
  have hnz : NeZero N := ⟨hN.ne'⟩
  refine ⟨N,hnz,L,B,u,⟨rfl,hL,hB,?_,hu⟩⟩
  change (N:ℚ) * d = 3*(B:ℚ)
  calc
    _ = (n:ℚ)*(3*P*d.den) * ((d.num:ℚ)/d.den) := by
      rw [Rat.num_div_den]
      unfold N L
      push_cast
      rfl
    _ = _ := by
      unfold B
      rw [Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast (R:=ℚ) d.num.toNat,
        Int.toNat_of_nonneg hp.le]
      field_simp [d.den_pos.ne']

variable {u : ZMod n → ℤ}

def inflate (N L : ℕ) (a : ZMod n) : ZMod N :=
  ((L * a.val : ℕ):ZMod N)

lemma Scale.inj (g : Scale n N L B b z ε u) :
    Function.Injective (inflate N L : ZMod n → ZMod N) := by
  intro a d h
  have hs (i : ZMod n) : L*i.val < N := by
    rw [g.expand,mul_comm n L]
    exact Nat.mul_lt_mul_of_pos_left i.val_lt g.pos
  have e := congrArg ZMod.val h
  unfold inflate at e
  rw [val_natCast_of_lt (hs a),val_natCast_of_lt (hs d)] at e
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left g.pos e)

lemma Scale.cast (g : Scale n N L B b z ε u) {i j : ℤ}
    (h : (i:ZMod n) = j) : (L:ZMod N) * (i:ZMod N) = (L:ZMod N) * (j:ZMod N) := by
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (i-j) n).mp
    (by rw [Int.cast_sub,h,sub_self])
  apply sub_eq_zero.mp
  rw [← mul_sub,← Int.cast_sub,ht,Int.cast_mul,Int.cast_natCast,← mul_assoc,
    ← Nat.cast_mul,mul_comm L n,← g.expand,ZMod.natCast_self,zero_mul]

def expandGraph (N : ℕ) (u : ZMod n → ℤ) : ZMod N → ZMod N :=
  fun j => (u (j.val : ZMod n) : ZMod N)

def mark (N L : ℕ) (b x : Load n) (u : ZMod n → ℤ) (p : ZMod n) : ZMod N :=
  (u p : ZMod N) + inflate N L (label x - label b) * (p.val:ZMod N)

lemma Scale.flatten (g : Scale n N L B b z ε u) (j : ZMod N) (x : Load n) :
    expandGraph N u j + inflate N L (label x-label b) * j =
      mark N L b x u (j.val : ZMod n) := by
  have e := g.cast (i:=(j.val:ℤ)) (j:=(((j.val:ZMod n).val):ℤ))
    (by rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val])
  rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at e
  unfold expandGraph mark inflate
  rw [Nat.cast_mul,mul_right_comm,mul_right_comm _ _ ((j.val:ZMod n).val:ZMod N),e]

lemma Scale.mark_difference (g : Scale n N L B b z ε u) (hn : 3 ≤ n)
    (hm : units x = units b) (p j : ZMod n) :
    ∃ q : ℤ, (N:ℚ)*(res z x j-res z x p) = q ∧
      (q:ZMod N) = mark N L b x u j - mark N L b x u p := by
  obtain ⟨r,hr,er⟩ := diff hn hm z j p
  refine ⟨u j - u p + (L:ℤ)*r,?_,?_⟩
  · push_cast
    rw [← g.integral,← g.integral,← hr,g.expand,Nat.cast_mul]
    ring
  · have ek := g.cast (i:=r) (j:=((j.val:ℤ)-p.val)*(label x-label b).val)
      (by push_cast; simp only [ZMod.natCast_zmod_val,er])
    unfold mark inflate
    push_cast at ek ⊢
    rw [ek]
    ring

lemma Scale.gap (g : Scale n N L B b z ε u) (hn : 3 ≤ n)
    (hm : units x = units b) (hx : x ∈ candidates K z ε)
    {p j : ZMod n} (hp : p ∈ crest z x) {h : ℕ} (hh : h < 3*B)
    (he : mark N L b x u j = mark N L b x u p + (h:ZMod N)) :
    h = 0 ∧ j ∈ crest z x := by
  obtain ⟨q,hq,eq⟩ := g.mark_difference hn hm p j
  have hdiv : (N:ℤ) ∣ (h:ℤ) - q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,Int.cast_natCast,eq,he]
    ring
  have hlo : (q:ℚ) ≤ 0 := by
    rw [← hq]
    exact mul_nonpos_of_nonneg_of_nonpos (size_pos N).le (sub_nonpos.mpr (crest_iff.mp hp j))
  have hhi : (h:ℚ)-q < N := by
    have hhn : (h:ℚ) < 3*B := by exact_mod_cast hh
    linarith only [hq,g.width,hhn,mul_le_mul_of_nonneg_left (bound hx p j) (size_pos N).le]
  have heq : (h:ℤ) - q = 0 := by
    have hq' : q ≤ 0 := by exact_mod_cast hlo
    have hh' : (h:ℤ)-q < N := by exact_mod_cast hhi
    by_contra hg
    exact hh'.not_ge (Int.le_of_dvd (by omega) hdiv)
  have hq' : q ≤ 0 := by exact_mod_cast hlo
  rw [show q = 0 by omega,Int.cast_zero] at hq
  have hh' := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (size_ne N))
  exact ⟨by omega,crest_iff.mpr (fun i => (crest_iff.mp hp i).trans_eq hh'.symm)⟩

noncomputable def code (N L : ℕ) (b : Load n) (z : Vec n) (u : ZMod n → ℤ)
    (x : Load n) (s : Fin B) : ZMod N × ZMod N :=
  (inflate N L (label x-label b),mark N L b x u (pick z x) + ((B+s.val:ℕ):ZMod N))

lemma Scale.maps (g : Scale n N L B b z ε u) (hn : 3 ≤ n)
    (hb : units b = K) (hx : x ∈ candidates K z ε) (s : Fin B) :
    code N L b z u x s ∈ missed (expandGraph N u) B := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i j t he
  change expandGraph N u i + inflate N L (label x-label b) * i =
    mark N L b x u (pick z x) + ((B+s.val:ℕ):ZMod N) + (j.val:ZMod N) - (t.val:ZMod N) at he
  rw [g.flatten] at he
  let h := B+s.val+j.val-t.val
  have eh : mark N L b x u (i.val:ZMod n) =
      mark N L b x u (pick z x) + (h:ZMod N) := by
    rw [he,show (h:ZMod N) = ((B+s.val:ℕ):ZMod N) + (j.val:ZMod N) - (t.val:ZMod N) from by
      unfold h; rw [Nat.cast_sub (by omega),Nat.cast_add]]
    ring
  have hh := (g.gap hn ((mass hx).trans hb.symm) hx (pick_mem z x)
    (show h < 3*B by unfold h; omega) eh).1
  unfold h at hh
  omega

lemma Scale.code_order (g : Scale n N L B b z ε u) (hn : 3 ≤ n)
    (he : ε < 1/2) (hb : units b = K)
    (hx : x ∈ candidates K z ε) (hy : y ∈ candidates K z ε)
    {s t : Fin B} (hst : t.val ≤ s.val)
    (e : code N L b z u x s = code N L b z u y t) : x = y ∧ s = t := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  have hℓ : label x = label y := sub_left_inj.mp (g.inj h₁)
  have hmark : mark N L b x u (pick z y) = mark N L b y u (pick z y) := by
    unfold mark
    rw [hℓ]
  have heq : mark N L b x u (pick z y) =
      mark N L b x u (pick z x) + ((s.val-t.val:ℕ):ZMod N) := by
    rw [hmark,Nat.cast_sub hst]
    push_cast at h₂
    linear_combination -h₂
  obtain ⟨e',hq⟩ := g.gap hn ((mass hx).trans hb.symm) hx (pick_mem z x)
    (show s.val-t.val < 3*B by omega) heq
  exact ⟨strict_inj hn he hx hy hℓ hq (pick_mem z y),Fin.ext (by omega)⟩

lemma Scale.code_count (g : Scale n N L B b z ε u) (hn : 3 ≤ n)
    (he : ε < 1/2) (hb : units b = K) :
    (candidates K z ε).card * B ≤ (missed (expandGraph N u) B).card := by
  rw [show (candidates K z ε).card * B =
    ((candidates K z ε) ×ˢ (univ : Finset (Fin B))).card by simp]
  apply card_le_card_of_injOn (fun p => code N L b z u p.1 p.2)
  · exact fun p h => g.maps hn hb (mem_product.mp h).1 p.2
  · rintro ⟨x,s⟩ hx ⟨y,t⟩ hy e
    have h₁ := (mem_product.mp hx).1
    have h₂ := (mem_product.mp hy).1
    rcases le_total t.val s.val with h|h
    · obtain ⟨rfl,rfl⟩ := g.code_order hn he hb h₁ h₂ h e
      rfl
    · obtain ⟨rfl,rfl⟩ := g.code_order hn he hb h₂ h₁ h e.symm
      rfl

lemma uniform (hn : 3 ≤ n) (h₀ : 0 ≤ ε) (he : ε < 1/2) (K : ℕ) (z : Vec n) :
    2 * ((candidates K z ε).card:ℚ) * (1-2*ε)^3 ≤ 27 := by
  rcases (candidates K z ε).eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  obtain ⟨N,hN,L,B,u,g⟩ := scale_exists b z he
  have hB : B ≤ N := by
    have h := mul_nonneg (size_pos N).le h₀
    have h' : (B:ℚ) ≤ N := by
      linarith only [g.width,h,Nat.cast_nonneg (α:=ℚ) B]
    exact_mod_cast h'
  have hc : 2 * (candidates K z ε).card * B^3 ≤ N^3 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (g.code_count hn he (mass hb)) (Nat.zero_le 2))
      (Nat.zero_le (B^2))
    apply le_trans _ (h.trans (strip_bound _ g.wide hB))
    exact le_of_eq (by ring)
  have hq : 2 * ((candidates K z ε).card:ℚ)*B^3 ≤ (N:ℚ)^3 := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (pow_pos (size_pos N) 3)
  have hh := congrArg (fun a : ℚ => a^3) g.width
  rw [mul_pow,mul_pow] at hh
  rw [mul_left_comm,hh]
  linarith only [hq]

/-! ## Count all lifts at a strictly positive center -/

def valid (a : ZMod n) (ε : ℚ) : Prop :=
  ((n / n.gcd a.val:ℕ):ℚ) * (1-2*ε) ≤ 1

instance (a : ZMod n) (ε : ℚ) : Decidable (valid a ε) := by
  unfold valid
  infer_instance

lemma valid_iff : valid a ε ↔ ((n-n.gcd a.val:ℕ):ℚ) ≤ (n:ℚ)*(2*ε) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : (0:ℚ) < n.gcd a.val := by exact_mod_cast Nat.gcd_pos_of_pos_left a.val hn
  have hg : n.gcd a.val ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)
  unfold valid
  rw [← mul_le_mul_iff_left₀ hd,mul_assoc]
  rw [mul_comm (1-2*ε),← mul_assoc,← Nat.cast_mul,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),Nat.cast_sub hg]
  constructor <;> intro h <;> linarith only [h]

lemma residue_bound (a i : ZMod n) : (i*a).val ≤ n-n.gcd a.val := by
  have hg : n.gcd a.val ∣ n - (i*a).val := by
    apply Nat.dvd_sub (Nat.gcd_dvd_left _ _)
    rw [val_mul,Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub ((Nat.gcd_dvd_right n a.val).trans (dvd_mul_left _ _))
      ((Nat.gcd_dvd_left n a.val).trans (dvd_mul_right _ _))
  have hl := (i*a).val_lt
  have hs := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hg
  omega

lemma residue_last (a : ZMod n) : (-a⁻¹*a).val = n-n.gcd a.val := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : n.gcd a.val ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)
  have hp : 0 < n.gcd a.val := Nat.gcd_pos_of_pos_left _ hn
  have he : -a⁻¹*a = ((n-n.gcd a.val:ℕ):ZMod n) := by
    rw [neg_mul,mul_comm,a.mul_inv_eq_gcd,Nat.gcd_comm,Nat.cast_sub hg,
      ZMod.natCast_self,zero_sub]
  rw [he,val_natCast_of_lt (by omega)]

lemma scaled_drop (hn : 3 ≤ n) (he : ε < 1/2)
    (hx : x ∈ candidates (units b) (scan b) ε) {p : ZMod n}
    (hp : p ∈ crest (scan b) x) (i : ZMod n) :
    (n:ℚ)*(res (scan b) x p-res (scan b) x i) =
      ((p-i)*(label x-label b)).val := by
  obtain ⟨t,ht,et⟩ := diff hn (mass hx) (scan b) p i
  have e (j) : res (scan b) b j = 0 := sub_self _
  rw [e,e,sub_zero,sub_zero] at ht
  have hlo : (0:ℤ) ≤ t := by
    exact_mod_cast (show (0:ℚ) ≤ t by
      rw [← ht]; exact mul_nonneg (size_pos n).le (sub_nonneg.mpr (crest_iff.mp hp i)))
  have hhi : t < (n:ℤ) := by
    exact_mod_cast (show (t:ℚ) < n by
      rw [← ht]
      simpa using mul_lt_mul_of_pos_left
        (show res (scan b) x p-res (scan b) x i < 1 by linarith only [bound hx p i,he])
        (size_pos n))
  have hv : t = (((p-i)*(label x-label b)).val:ℤ) := by
    rw [← et,ZMod.val_intCast,Int.emod_eq_of_lt hlo hhi]
  rw [ht]
  exact_mod_cast hv

lemma center_valid (hn : 3 ≤ n) (he : ε < 1/2)
    (hx : x ∈ candidates (units b) (scan b) ε) : valid (label x-label b) ε := by
  let p := pick (scan b) x
  let a := label x-label b
  have hp : p ∈ crest (scan b) x := pick_mem (scan b) x
  have ht := scaled_drop hn he hx hp (p+a⁻¹)
  rw [show p-(p+a⁻¹) = -a⁻¹ by ring] at ht
  change _ = ((-a⁻¹*a).val:ℚ) at ht
  rw [residue_last] at ht
  rw [valid_iff,← ht]
  exact mul_le_mul_of_nonneg_left (bound hx _ _) (size_pos n).le

def descent (a p i : ZMod n) : ℚ := -(((p-i)*a).val:ℚ)/n

lemma descent_change (a p : ZMod n) : Change (descent a p) a := by
  intro i j
  refine ⟨(((p-j)*a).val:ℤ)-((p-i)*a).val,?_,?_⟩
  · unfold descent
    push_cast
    field_simp [size_ne n]
    ring
  · push_cast
    simp only [ZMod.natCast_zmod_val]
    ring

lemma descent_bounds (a p i : ZMod n) : -1 < descent a p i ∧ descent a p i ≤ 0 := by
  unfold descent
  rw [lt_div_iff₀ (size_pos n),div_le_iff₀ (size_pos n)]
  have h : (((p-i)*a).val:ℚ) < n := by exact_mod_cast ((p-i)*a).val_lt
  constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℚ) ((p-i)*a).val]

lemma descent_fit (hv : valid a ε) (p i j : ZMod n) :
    descent a p i - descent a p j ≤ 2*ε := by
  have hh : (((p-j)*a).val:ℚ) ≤ ((n-n.gcd a.val:ℕ):ℚ) := by
    exact_mod_cast residue_bound a (p-j)
  have hi := (descent_bounds a p i).2
  have hj : -(2*ε) ≤ descent a p j := by
    unfold descent
    rw [le_div_iff₀ (size_pos n)]
    linarith only [hh,valid_iff.mp hv]
  linarith only [hi,hj]

lemma descent_charge (a p i : ZMod n) : lap (descent a p) i ≤ 1 := by
  obtain ⟨t,ht⟩ := (descent_change a p).integral i
  have h : t < 2 := by
    exact_mod_cast (show (t:ℚ) < 2 by
      rw [← ht,lap]
      linarith only [(descent_bounds a p i).2,(descent_bounds a p (i+1)).1,
        (descent_bounds a p (i-1)).1])
  rw [ht]
  exact_mod_cast (show t ≤ 1 by omega)

noncomputable def centerKey (b x : Load n) : ZMod n × ZMod n :=
  (label x-label b,pick (scan b) x * (label x-label b))

lemma center_injective (hn : 3 ≤ n) (he : ε < 1/2) (b : Load n) :
    Set.InjOn (centerKey b) ↑(candidates (units b) (scan b) ε) := by
  intro x hx y hy e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  have hℓ := sub_left_inj.mp h₁
  have ht := scaled_drop hn he hx (pick_mem (scan b) x) (pick (scan b) y)
  rw [sub_mul,h₂,h₁,sub_self,ZMod.val_zero,Nat.cast_zero] at ht
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (size_ne n))
  exact strict_inj hn he hx hy hℓ
    (crest_iff.mpr fun i => (crest_iff.mp (pick_mem (scan b) x) i).trans_eq eq)
    (pick_mem (scan b) y)

lemma center_surjective (hn : 3 ≤ n) (hb : ∀ i, 1 ≤ b i) (hv : valid a ε)
    (p : ZMod n) :
    ∃ x ∈ candidates (units b) (scan b) ε, centerKey b x = (a,p*a) := by
  have hp (i) : lap (descent a p) i ≤ b i :=
    (descent_charge a p i).trans (by exact_mod_cast hb i)
  obtain ⟨x,hx,hℓ,he⟩ := fitted (z:=scan b) hn rfl (descent_change a p)
    hp (descent a p) (fun i => by ring) (descent_fit hv p)
  let q := pick (scan b) x
  have hq : q ∈ crest (scan b) x := pick_mem (scan b) x
  have h₀ : descent a p p = 0 := by simp [descent]
  have hq' : descent a p q = 0 := by
    linarith only [he p q,crest_iff.mp hq p,(descent_bounds a p q).2,h₀]
  have hval : ((p-q)*a).val = 0 := by
    unfold descent at hq'
    have h := (div_eq_zero_iff.mp hq').resolve_right (size_ne n)
    exact_mod_cast neg_eq_zero.mp h
  have h := (ZMod.val_eq_zero _).mp hval
  rw [sub_mul] at h
  refine ⟨x,hx,?_⟩
  unfold centerKey
  rw [hℓ,sub_eq_zero.mp h]

lemma center_image (hn : 3 ≤ n) (he : ε < 1/2) (hb : ∀ i, 1 ≤ b i) :
    (candidates (units b) (scan b) ε).image (centerKey b) =
      (univ.filter fun a : ZMod n => valid a ε).biUnion
        (fun a => ({a} : Finset (ZMod n)) ×ˢ values a) := by
  ext v
  obtain ⟨a,t⟩ := v
  constructor
  · intro h
    obtain ⟨x,hx,hkey⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkey
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,center_valid hn he hx⟩,
      mem_product.mpr ⟨mem_singleton_self _,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩⟩
  · intro h
    obtain ⟨a',ha,ht⟩ := mem_biUnion.mp h
    obtain ⟨e,ht'⟩ := mem_product.mp ht
    change a ∈ ({a'} : Finset (ZMod n)) at e
    change t ∈ values a' at ht'
    obtain rfl := mem_singleton.mp e
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht'
    exact mem_image.mpr (center_surjective hn hb (mem_filter.mp ha).2 p)

lemma exact_center (hn : 3 ≤ n) (he : ε < 1/2) (hb : ∀ i, 1 ≤ b i) :
    (candidates (units b) (scan b) ε).card = centered n ε := by
  let T := univ.filter fun a : ZMod n => valid a ε
  have hd : (↑T : Set (ZMod n)).PairwiseDisjoint
      (fun a => ({a} : Finset (ZMod n)) ×ˢ values a) := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro s hi hj
    exact hij ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1))
  rw [← card_image_of_injOn (center_injective hn he b),center_image hn he hb,
    card_biUnion hd]
  simp only [card_product,card_singleton,one_mul,value_count,T,sum_filter]
  rfl

/-! ## Simultaneous denominators and the cubic lower bound -/

lemma cutoff_bounds (hD : 1 ≤ D) :
    0 ≤ cutoff D ∧ cutoff D < 1/2 ∧ 1-2*cutoff D = 1/(D:ℚ) := by
  have h : (0:ℚ) < D := by exact_mod_cast hD
  have ht := (div_le_iff₀ h).mpr (show (1:ℚ) ≤ 1*D by
    rw [one_mul]; exact_mod_cast hD)
  have hp := div_pos (one_pos : (0:ℚ) < 1) h
  unfold cutoff
  exact ⟨by linarith only [ht],by linarith only [hp],by ring⟩

lemma cutoff_count (n : ℕ) [NeZero n] (hD : 1 ≤ D)
    (hm : ∀ q : ℕ, 1 ≤ q → q ≤ D → q ∣ n) :
    centered n (cutoff D) = lowerCount D := by
  classical
  let T := Icc 1 D
  have hpos : (0:ℚ) < D := by exact_mod_cast hD
  have hstep (a : ZMod n) :
      (if ((n / n.gcd a.val:ℕ):ℚ) * (1-2*cutoff D) ≤ 1 then
          n / n.gcd a.val else 0) =
      ∑ q ∈ T, if addOrderOf a = q then q else 0 := by
    have hq : 1 ≤ addOrderOf a := addOrderOf_pos _
    rw [← period_formula,(cutoff_bounds hD).2.2,← mul_div_assoc,mul_one]
    have e : ((addOrderOf a:ℚ)/D ≤ 1) ↔ addOrderOf a ≤ D := by
      rw [div_le_iff₀ hpos,one_mul,Nat.cast_le]
    simp only [e,sum_ite_eq,T,mem_Icc,hq,true_and]
  unfold centered
  simp_rw [hstep]
  rw [sum_comm,lowerCount]
  apply sum_congr rfl
  intro q hq
  have hd : q ∣ Fintype.card (ZMod n) := by
    rw [ZMod.card]
    exact hm q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
  rw [← sum_filter,sum_const,smul_eq_mul,IsAddCyclic.card_addOrderOf_eq_totient hd,
    mul_comm]

lemma complete_center (hn : 3 ≤ n) (hD : 1 ≤ D)
    (hm : ∀ q : ℕ, 1 ≤ q → q ≤ D → q ∣ n) :
    (candidates n (scan (fun _ : ZMod n => 1)) (cutoff D)).card = lowerCount D := by
  have ht := exact_center (b:=fun _ : ZMod n => 1) hn (cutoff_bounds hD).2.1
    (fun _ => le_rfl)
  rw [cutoff_count n hD hm] at ht
  simpa [units,ZMod.card] using ht

lemma totient_double (D : ℕ) :
    2 * (∑ q ∈ Icc 1 D, D/q*q.totient) = D*(D+1) := by
  have hc (q : ℕ) : ((Icc 1 D).filter fun j => q ∣ j).card = D/q := by
    rw [← Nat.card_multiples']
    congr 1
    ext j
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  have ht (j : ℕ) (hj : j ∈ Icc 1 D) :
      j = ∑ q ∈ Icc 1 D, if q ∣ j then q.totient else 0 := by
    have hp := (mem_Icc.mp hj).1
    have hl := (mem_Icc.mp hj).2
    rw [← sum_filter]
    have he : (Icc 1 D).filter (fun q => q ∣ j) = j.divisors := by
      ext q
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      intro h
      have hu := Nat.pos_of_dvd_of_pos h.1 hp
      have hv := Nat.le_of_dvd hp h.1
      exact ⟨⟨hu,hv.trans hl⟩,h.1⟩
    rw [he,Nat.sum_totient]
  have hs : (∑ j ∈ Icc 1 D, j) = ∑ q ∈ Icc 1 D, D/q*q.totient := by
    rw [sum_congr rfl ht,sum_comm]
    apply sum_congr rfl
    intro q _
    rw [← sum_filter,sum_const,hc,smul_eq_mul]
  have he : Icc 1 D = (range (D+1)).erase 0 := by
    ext i
    simp only [mem_Icc,mem_erase,mem_range]
    omega
  have hzero : (∑ i ∈ (range (D+1)).erase 0, i) = ∑ i ∈ range (D+1), i := by
    simpa only [zero_add] using add_sum_erase (range (D+1)) (fun j => j)
      (show 0 ∈ range (D+1) by simp)
  rw [← hs,he,hzero,mul_comm 2,Finset.sum_range_id_mul_two,
    Nat.add_sub_cancel,mul_comm]

lemma floor_weight (D q : ℕ) :
    D * (D/q*q.totient) ≤ (if q ≤ D/3 then D^2 else 0) + 6*(q*q.totient) := by
  by_cases h : q ≤ D/3
  · rw [ite_eq_left h]
    have hl : D/q*q.totient ≤ D :=
      (Nat.mul_le_mul_left _ (Nat.totient_le q)).trans (Nat.div_mul_le_self D q)
    exact (Nat.mul_le_mul_left D hl).trans (by rw [pow_two]; omega)
  rw [ite_eq_right h,zero_add]
  have hq : D/q ≤ 2 := by
    have ht := (Nat.div_lt_iff_lt_mul (show 0 < q by omega)).mpr
      (show D < 3*q by omega)
    omega
  calc
    _ ≤ (3*q)*(2*q.totient) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hq)
    _ = _ := by ring

lemma cubic_lower (D : ℕ) : D^3 ≤ 36 * lowerCount D := by
  have h := sum_le_sum (s:=Icc 1 D) (fun q _ => floor_weight D q)
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← mul_sum] at h
  have ht : ((Icc 1 D).filter fun q => q ≤ D/3) = Icc 1 (D/3) := by
    ext q
    simp only [mem_filter,mem_Icc]
    omega
  rw [ht,Nat.card_Icc,Nat.add_sub_cancel] at h
  have ht' := congrArg (fun u : ℕ => D*u) (totient_double D)
  have hu : 3*(D/3)*D^2 ≤ D*D^2 :=
    Nat.mul_le_mul_right _ (by omega)
  unfold lowerCount
  linarith only [h,ht',hu,Nat.zero_le (D^2)]

lemma lower_family (hD : 1 ≤ D) :
    ∃ (n : ℕ) (_h : NeZero n), 3 ≤ n ∧ ∃ z : Vec n,
      D^3 ≤ 54 * (candidates n z (cutoff D)).card := by
  let n := D.factorial*3
  have hn : 3 ≤ n := by unfold n; have := D.factorial_pos; omega
  have hnz : NeZero n := ⟨by omega⟩
  have hm (q : ℕ) (hu : 1 ≤ q) (hv : q ≤ D) : q ∣ n :=
    (Nat.dvd_factorial hu hv).trans (dvd_mul_right _ _)
  refine ⟨n,hnz,hn,scan (fun _ : ZMod n => 1),?_⟩
  rw [complete_center hn hD hm]
  exact (cubic_lower D).trans (Nat.mul_le_mul_right _ (by decide))

theorem solution : ScanCubicTarget :=
  ⟨fun _ _ f _ h₀ hB => strip_bound f h₀ hB,
    fun _ _ hn _ h₀ he => ⟨uniform hn h₀ he,fun _ hb => exact_center hn he hb⟩,
    fun D hD => ⟨(cubic_lower D).trans (Nat.mul_le_mul_right _ (by decide)),
      fun _ _ hn => complete_center hn hD, lower_family hD⟩⟩

end ScanCubic
