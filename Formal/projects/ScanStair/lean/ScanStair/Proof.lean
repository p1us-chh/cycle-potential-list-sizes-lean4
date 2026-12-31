module

public import ScanStair.Target
public import ScanWindow.Proof
public import ScanFarey.Proof
import Mathlib.Tactic

@[expose] public section

namespace ScanStair
open Finset ScanFarey ScanWindow ScanSaturation

set_option maxHeartbeats 1300000

variable {x y s M L N P R A Q c t T : ℤ}

/-! ## Integer staircases -/

def ramp (M x : ℤ) : ℤ :=
  M*((x+1)*(x/M)-M*((x/M)*(x/M+1)/2))

def bend (M L c s : ℤ) : ℤ :=
  M*(s/M)-if L ∣ s then c else 0

/-- The shift so far. The completed prefix product is N = R*A.
Q and R are the largest and smallest prime in that prefix. -/
structure Stage (N Q R A t T : ℤ) (X S : ℤ → ℤ) : Prop where
  qpos : 0 < Q
  apos : 0 < A
  rpos : 1 < R
  product : N = R*A
  divides : Q ∣ N
  parity : 2 ∣ N → 2 ∣ T
  digit : ∀ x, Q ∣ X x - x
  sep : ∀ x y, Q ∣ x-y → ¬ N ∣ x-y →
    ∃ d : ℤ, d ∣ A ∧ d ∣ x-y ∧ ¬ Q*d ∣ X x-X y
  period : ∀ x y k, x-y=N*k →
    2*(X x-X y)=Q*k*(2*A-N*(t*(x+y)+T))
  step : ∀ s, X s-X (s-1) = 1-Q*S s
  slope : ∀ s, 0 < s → 0 ≤ S s ∧ S s ≤ t*s ∧ S s ≤ S (s+1)

/-- A correction used at one factor extension. -/
structure Patch (N L c T b U : ℤ) (G V : ℤ → ℤ) : Prop where
  parity : 2 ∣ L → 2 ∣ T+U
  divisible : ∀ x, N ∣ G x
  period : ∀ x y, L ∣ x-y →
    2*(G x-G y)=(x-y)*(b*(x+y)+U)
  step : ∀ s, G s-G (s-1)=V s+c*(s/L-(s-1)/L)
  slope : ∀ s, 0 < s → 0 ≤ V s ∧ V s ≤ b*s ∧ V s ≤ V (s+1)

lemma div_jump (hM : 0 < M) (s : ℤ) :
    (s-1)/M = s/M - if M ∣ s then 1 else 0 := by
  have a := Int.emod_add_mul_ediv s M
  have b := Int.emod_nonneg s hM.ne'
  have c := Int.emod_lt_of_pos s hM
  split
  · next h =>
    rw [Int.emod_eq_zero_of_dvd h] at a
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hM]
      linarith only [a]
    rw [Int.le_ediv_iff_mul_le hM]
    linarith only [a,hM]
  · next h =>
    have : s%M ≠ 0 := fun e => h (Int.dvd_of_emod_eq_zero e)
    have b' := lt_of_le_of_ne b this.symm
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hM]
      linarith only [a,c]
    rw [Int.le_ediv_iff_mul_le hM]
    linarith only [a,b']

lemma ramp_eq (M x : ℤ) :
    2*ramp M x = M*(2*(x+1)*(x/M)-M*(x/M)*(x/M+1)) := by
  unfold ramp
  linear_combination -M^2 *
    Int.mul_ediv_cancel_of_dvd (Int.two_dvd_mul_add_one (x/M))

lemma ramp_step (hM : 0 < M) (s : ℤ) :
    ramp M s-ramp M (s-1) = M*(s/M) := by
  have e := ramp_eq M (s-1)
  rw [div_jump hM] at e
  split at e
  · next h =>
    have a := Int.mul_ediv_cancel_of_dvd h
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination (ramp_eq M s) - e - 2*M*a
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination (ramp_eq M s) - e

lemma ramp_period (hM : 0 < M) (h : M ∣ x-y) :
    2*(ramp M x-ramp M y)=(x-y)*(x+y+2-M) := by
  obtain ⟨k,hk⟩ := h
  have e := ramp_eq M x
  have hx : x = y+M*k := by omega
  rw [hx, Int.add_mul_ediv_left _ _ hM.ne'] at e
  rw [hx]
  linear_combination e - ramp_eq M y

lemma bend_range (hM : 0 < M) (hc : 0 ≤ c) (hm : c ≤ M)
    (hL : M ∣ L) (hs : 0 < s) :
    0 ≤ bend M L c s ∧ bend M L c s ≤ s ∧ bend M L c s ≤ bend M L c (s+1) := by
  have hu : M*(s/M) ≤ s := by rw [mul_comm]; exact Int.ediv_mul_le _ hM.ne'
  have ha : (if L ∣ s then c else 0) ≤ M*(s/M) := by
    split
    · next h =>
      have hdiv := hL.trans h
      rw [Int.mul_ediv_cancel_of_dvd hdiv]
      exact hm.trans (Int.le_of_dvd hs hdiv)
    · exact mul_nonneg hM.le (Int.ediv_nonneg hs.le hM.le)
  have h₁ : 0 ≤ (if L ∣ s then c else 0) := by split <;> omega
  have h' : (if L ∣ s+1 then c else 0) ≤ M*(if M ∣ s+1 then 1 else 0) := by
    split
    · next h => rw [ite_eq_left (hL.trans h),mul_one]; exact hm
    split <;> simp [hM.le]
  have he := div_jump hM (s+1)
  rw [add_sub_cancel_right] at he
  unfold bend
  exact ⟨by omega,by omega,by linarith only [congrArg (M*·) he,h₁,h']⟩

lemma patch_exists (hN : 0 < N) (hL : 0 < L) (h : N ∣ L)
    (hT : 2 ∣ N → 2 ∣ T) (hc : 0 ≤ c) (hc' : c ≤ N) :
    ∃ U G V, Patch N L c T 1 U G V := by
  have choose : ∃ M : ℤ, N ∣ M ∧ M ∣ L ∧ N ≤ M ∧ (2 ∣ L → 2 ∣ T+(2-M)) := by
    by_cases e : 2 ∣ T
    · exact ⟨L,h,dvd_refl _,Int.le_of_dvd hL h,by omega⟩
    exact ⟨N,dvd_refl _,h,le_rfl,by omega⟩
  obtain ⟨M,hd,h₁,h₂,h₃⟩ := choose
  have hM := hN.trans_le h₂
  refine ⟨2-M,ramp M,bend M L c,h₃,?_,?_,?_,?_⟩
  · intro x
    exact dvd_mul_of_dvd_left hd _
  · intro x y hxy
    rw [ramp_period hM (h₁.trans hxy)]
    ring
  · intro s
    rw [ramp_step hM,bend,div_jump hL]
    split <;> ring
  · intro s hs
    simpa only [one_mul] using bend_range hM hc (hc'.trans h₂) h₁ hs

lemma patch_zero (hT : 2 ∣ N*P → 2 ∣ T) :
    Patch N (N*P) 0 T 0 0 (fun _ => 0) (fun _ => 0) := by
  exact ⟨by simpa using hT,by simp,by simp,by simp,by simp⟩

/-! ## Extending a prefix by one factor -/

variable {X S G V : ℤ → ℤ} {b U : ℤ}

lemma Stage.pos (h : Stage N Q R A t T X S) : 0 < N :=
  h.product.symm ▸ mul_pos (by have := h.rpos; omega : 0 < R) h.apos

lemma Stage.divA (h : Stage N Q R A t T X S) : A ∣ N := ⟨R, by rw [h.product]; ring⟩

lemma Stage.residue (h : Stage N Q R A t T X S) (k : ℤ) (hk : x-y=N*k) :
    ∃ z : ℤ, X x-X y=Q*A*k + Q*N*z := by
  let J := t*(x+y)+T
  have he := h.period x y k hk
  have hv : 2 ∣ k*J := by
    by_cases hn : 2 ∣ N
    · have hs : 2 ∣ x-y := by rw [hk]; exact dvd_mul_of_dvd_left hn _
      have hsum : 2 ∣ x+y := by omega
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hsum _) (h.parity hn)) _
    have e : 2 ∣ Q*(N*(k*J)) := ⟨Q*A*k-(X x-X y),by unfold J; linarith only [he]⟩
    rw [← even_iff_two_dvd,Int.even_mul,Int.even_mul,even_iff_two_dvd,
      even_iff_two_dvd,even_iff_two_dvd] at e
    exact (e.resolve_left (fun a => hn (a.trans h.divides))).resolve_left hn
  obtain ⟨z,hz⟩ := hv
  refine ⟨-z,?_⟩
  unfold J at hz
  linarith only [he,congrArg (fun w => Q*N*w) hz]

lemma digit_bound (hN : 0 < N) (hP : 0 < P) {k : ℤ} (hk : x-y=N*k) :
    |k-P*(x/(N*P)-y/(N*P))| < P := by
  have hl := mul_pos hN hP
  have h (z : ℤ) : 0 ≤ z-N*P*(z/(N*P)) ∧ z-N*P*(z/(N*P)) < N*P := by
    have e := Int.emod_add_mul_ediv z (N*P)
    have f := Int.emod_nonneg z hl.ne'
    have g := Int.emod_lt_of_pos z hl
    omega
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hN.le
    linarith only [hk,(h x).1,(h y).2]
  · apply lt_of_mul_lt_mul_left _ hN.le
    linarith only [hk,(h x).2,(h y).1]

def extend (N P Q c : ℤ) (G X : ℤ → ℤ) (x : ℤ) : ℤ :=
  X x + Q*(c*(x/(N*P))-G x)

lemma separate_new (h : Stage N Q R A t T X S) (hP : 0 < P) (hle : P ≤ R)
    (g : Patch N (N*P) (A*(R-P)) T b U G V)
    (hn : N ∣ x-y) (hl : ¬ N*P ∣ x-y) :
    ¬ Q*N ∣ extend N P Q (A*(R-P)) G X x-extend N P Q (A*(R-P)) G X y := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨z,hz⟩ := h.residue k hk
  obtain ⟨w,hw⟩ := dvd_sub (g.divisible x) (g.divisible y)
  rintro ⟨u,hu⟩
  let j := x/(N*P)-y/(N*P)
  have hd : R ∣ k-P*j := by
    refine ⟨u-z-j+w,?_⟩
    apply mul_left_cancel₀ (mul_pos h.qpos h.apos).ne'
    unfold extend at hu
    unfold j
    have e := h.product
    linear_combination hu - hz + Q*hw + Q*(u-z+w)*e
  have he : k-P*j=0 :=
    Int.eq_zero_of_abs_lt_dvd hd ((digit_bound h.pos hP hk).trans_le hle)
  exact hl ⟨j,by rw [hk,sub_eq_zero.mp he,mul_assoc]⟩

lemma separate_old (h : Stage N Q R A t T X S)
    (g : Patch N (N*P) (A*(R-P)) T b U G V)
    (hq : Q ∣ x-y) (hn : ¬ N ∣ x-y) :
    ∃ d : ℤ, d ∣ N ∧ d ∣ x-y ∧
      ¬ Q*d ∣ extend N P Q (A*(R-P)) G X x-extend N P Q (A*(R-P)) G X y := by
  obtain ⟨d,hd,h₁,h₂⟩ := h.sep x y hq hn
  have hdN := hd.trans h.divA
  refine ⟨d,hdN,h₁,fun hx => h₂ ?_⟩
  have hw (v : ℤ) : d ∣ A*(R-P)*(v/(N*P))-G v :=
    dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) (hdN.trans (g.divisible v))
  have hc : Q*d ∣ Q*((A*(R-P)*(x/(N*P))-G x)-(A*(R-P)*(y/(N*P))-G y)) :=
    mul_dvd_mul_left Q (dvd_sub (hw x) (hw y))
  convert dvd_sub hx hc using 1
  unfold extend
  ring

lemma Stage.append (h : Stage N Q R A t T X S) (hp : 1 < P) (hle : P ≤ R)
    (g : Patch N (N*P) (A*(R-P)) T b U G V) :
    Stage (N*P) Q P N (t+b) (T+U)
      (extend N P Q (A*(R-P)) G X) (fun s => S s + V s) := by
  have hP : 0 < P := by omega
  have hL := mul_pos h.pos hP
  refine ⟨h.qpos,h.pos,hp,mul_comm _ _,dvd_mul_of_dvd_left h.divides _,g.parity,
    ?_,?_,?_,?_,?_⟩
  · intro x
    unfold extend
    rw [add_sub_right_comm]
    exact dvd_add (h.digit x) (dvd_mul_right _ _)
  · intro x y hq hn
    by_cases he : N ∣ x-y
    · exact ⟨N,dvd_refl _,he,separate_new h hP hle g he hn⟩
    exact separate_old h g hq he
  · intro x y k hk
    have hi : x-y=N*(P*k) := by rw [hk,mul_assoc]
    have ho := h.period x y _ hi
    have hg := g.period x y ⟨k,hk⟩
    rw [hk] at hg
    have hv : x/(N*P)=y/(N*P)+k := by
      rw [show x=y+N*P*k by omega,Int.add_mul_ediv_left _ _ hL.ne']
    unfold extend
    rw [hv]
    linear_combination ho - Q*hg - 2*Q*k*h.product
  · intro s
    unfold extend
    linear_combination h.step s - Q*g.step s
  · intro s hs
    obtain ⟨a,b,c⟩ := h.slope _ hs
    obtain ⟨d,e,f⟩ := g.slope _ hs
    exact ⟨add_nonneg a d,by rw [add_mul]; exact add_le_add b e, add_le_add c f⟩

def Built (N Q R t : ℤ) := ∃ A T X S, Stage N Q R A t T X S

lemma initial (hq : 1 < Q) : Built Q Q Q 0 := by
  refine ⟨1,0,id,fun _ => 0,by omega,by omega,hq,by ring,dvd_refl _,by simp,
    by simp,fun _ _ hq hn => (hn hq).elim,?_,by simp,by simp⟩
  intro x y k h
  change 2*(x-y)=_
  rw [h]
  ring

lemma Built.repeat_prime (h : Built N Q R t) : Built (N*R) Q R t := by
  obtain ⟨A,T,X,S,h⟩ := h
  have e : 2 ∣ N*R → 2 ∣ T := by
    intro e
    rw [← even_iff_two_dvd,Int.even_mul,even_iff_two_dvd,even_iff_two_dvd] at e
    apply h.parity
    rcases e with e|e
    · exact e
    · rw [h.product]
      exact dvd_mul_of_dvd_left e _
  have g : Patch N (N*R) (A*(R-R)) T 0 0 (fun _ => 0) (fun _ => 0) := by
    rw [sub_self,mul_zero]
    exact patch_zero e
  have w := h.append h.rpos le_rfl g
  rw [add_zero] at w
  exact ⟨_,_,_,_,w⟩

lemma Built.new_prime (h : Built N Q R t) (hp : 1 < P) (he : P < R) :
    Built (N*P) Q P (t+1) := by
  obtain ⟨A,T,X,S,h⟩ := h
  have hl := mul_pos h.pos (show 0 < P by omega)
  have hc := mul_nonneg h.apos.le (sub_nonneg.mpr he.le)
  have hc' : A*(R-P) ≤ N := by
    rw [h.product,mul_comm R]
    exact mul_le_mul_of_nonneg_left (by omega) h.apos.le
  obtain ⟨U,G,V,g⟩ := patch_exists h.pos hl (dvd_mul_right _ _) h.parity hc hc'
  exact ⟨_,_,_,_,h.append hp he.le g⟩

/-! ## Building all prime prefixes -/

variable {n m q p : ℕ}

lemma primes (hn : 2 ≤ n) (hq : Largest n q) :
    Built n q n.minFac (n.primeFactors.card-1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ n := Nat.minFac_dvd n
    obtain ⟨m,hm⟩ := hd
    have he : n=m*p := hm.trans (mul_comm _ _)
    have hm' : m ≠ 0 := by rintro rfl; simp at he; omega
    have hmpos := Nat.pos_of_ne_zero hm'
    have hlt : m < n := by rw [he]; exact lt_mul_of_one_lt_right hmpos hp.one_lt
    have hle : p ≤ q := hq.2.2 p hp (Nat.minFac_dvd _)
    have heq : n.primeFactors = insert p m.primeFactors := by
      rw [he,Nat.primeFactors_mul hm' hp.ne_zero,hp.primeFactors,Finset.union_singleton]
    by_cases h₁ : m = 1
    · have hnp : n=p := by rw [he,h₁,one_mul]
      have hqp : q=p := le_antisymm (hnp ▸ Nat.le_of_dvd (by omega : 0 < n) hq.2.1) hle
      have hc : n.primeFactors.card=1 := by rw [heq,h₁]; simp
      change Built n q p _
      rw [hc,hnp,hqp,Nat.cast_one,sub_self]
      exact initial (by exact_mod_cast hp.one_lt)
    have hm2 : 2 ≤ m := by omega
    have hr := Nat.minFac_prime h₁
    have hmn : m ∣ n := ⟨p,he⟩
    have hpr : p ≤ m.minFac :=
      Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd m).trans hmn)
    have hql : Largest m q := by
      refine ⟨hq.1,?_,fun d hdr hdm => hq.2.2 _ hdr (hdm.trans hmn)⟩
      have hqd := hq.2.1
      rw [he] at hqd
      rcases hq.1.dvd_mul.mp hqd with h|h
      · exact h
      have hqp := Nat.le_of_dvd hp.pos h
      have hq' := hq.2.2 m.minFac hr ((Nat.minFac_dvd m).trans hmn)
      rw [show q=m.minFac by omega]
      exact Nat.minFac_dvd _
    have h := ih m hlt hm2 hql
    change Built n q p _
    rw [heq,he,Nat.cast_mul]
    rcases eq_or_lt_of_le hpr with e|e
    · have hpm : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp,e.symm ▸ Nat.minFac_dvd m,hm'⟩
      rw [insert_eq_of_mem hpm,e]
      exact h.repeat_prime
    have hpm : p ∉ m.primeFactors := fun hp' =>
      e.not_ge (Nat.minFac_le_of_dvd hp.two_le (Nat.mem_primeFactors.mp hp').2.1)
    rw [card_insert_of_notMem hpm,Nat.cast_add,Nat.cast_one,
      show (m.primeFactors.card:ℤ)+1-1=m.primeFactors.card-1+1 by ring]
    exact h.new_prime (by exact_mod_cast hp.one_lt) (by exact_mod_cast e)

/-! ## Reduction modulo the order -/

lemma Stage.no_collision (h : Stage N Q R A t T X S)
    (hne : ¬ N ∣ x-y) (a k : ℤ) :
    X x-X y+Q*(x-y)*a ≠ N*Q*k := by
  intro e
  have hd : Q ∣ x-y := by
    obtain ⟨u,hu⟩ := h.digit x
    obtain ⟨v,hv⟩ := h.digit y
    refine ⟨N*k-(x-y)*a-u+v,?_⟩
    linarith only [e,hu,hv]
  obtain ⟨d,hdA,hxy,hbad⟩ := h.sep x y hd hne
  apply hbad
  obtain ⟨r,hr⟩ := hdA.trans h.divA
  obtain ⟨z,hz⟩ := hxy
  refine ⟨r*k-z*a,?_⟩
  linear_combination e + Q*k*hr - Q*a*hz

variable [NeZero n]

def raw (n : ℕ) (X : ℤ → ℤ) (i : ZMod n) := X i.val

lemma word_clear (h : Stage n q R A t T X S) (hq : 0 < q) :
    Clear (reduced (raw n X) hq) 1 := by
  intro a i j hij
  have hn : ¬ (n:ℤ) ∣ (i.val:ℤ)-j.val := by
    intro e
    have he := Int.eq_zero_of_abs_lt_dvd e (by
      have := i.val_lt
      have := j.val_lt
      rw [abs_lt]
      omega)
    exact hij (ZMod.val_injective _ (by omega))
  let w := ((reduced (raw n X) hq i).val:ℤ) - (reduced (raw n X) hq j).val +
    q*((i.val:ℤ)-j.val)*a.val
  let M := (n*q:ℤ)
  change (1:ℤ) ≤ w % M
  have hp : 0 < M := by unfold M; exact_mod_cast Nat.mul_pos (NeZero.pos n) hq
  have hu := Int.emod_nonneg w hp.ne'
  by_contra! hn'
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero (show w%M=0 by omega)
  apply h.no_collision hn a.val (k+raw n X i/M-raw n X j/M)
  unfold w at hk
  rw [reduced_eq,reduced_eq] at hk
  unfold M raw at *
  linarith only [hk]

lemma suc_cases (i : ZMod n) :
    (i.val+1<n ∧ (i+1).val=i.val+1) ∨ (i.val+1=n ∧ (i+1).val=0) := by
  have he : ((i.val+1:ℕ):ZMod n)=i+1 := by simp
  rw [← he]
  rcases lt_or_eq_of_le (show i.val+1 ≤ n from i.val_lt) with e|e
  · exact Or.inl ⟨e,ZMod.val_natCast_of_lt e⟩
  · exact Or.inr ⟨e,by rw [e]; simp⟩

def line (n : ℕ) (A : ℤ) (S : ℤ → ℤ) (i : ZMod n) : ℤ :=
  S (i.val+1)-1 + if i.val+1=n then A else 0

lemma raw_drop (h : Stage n q R A t T X S) (i : ZMod n) :
    ∃ z : ℤ, raw n X i-raw n X (i+1) =
      (q:ℤ)*(line n A S i + 1 + n*z)-1 := by
  have hu := h.step ((i.val:ℤ)+1)
  rw [add_sub_cancel_right] at hu
  unfold raw line
  rcases suc_cases i with ⟨e,f⟩|⟨e,f⟩
  · refine ⟨0,?_⟩
    rw [ite_eq_right e.ne,f,Nat.cast_add,Nat.cast_one]
    linarith only [hu]
  · obtain ⟨z,hz⟩ := h.residue (x:=n) (y:=0) 1 (by ring)
    have he : (i.val:ℤ)+1=n := by exact_mod_cast e
    refine ⟨z,?_⟩
    rw [ite_eq_left e,f,Nat.cast_zero]
    rw [he] at hu ⊢
    linarith only [hu,hz]

lemma reduced_line (h : Stage n q R A t T X S) (hq : 0 < q) (i : ZMod n) :
    slopes (reduced (raw n X) hq) i % n = line n A S i % n := by
  obtain ⟨z,hz⟩ := raw_drop h i
  let M := (n*q:ℤ)
  let w := z-raw n X i/M+raw n X (i+1)/M
  have he : slopes (reduced (raw n X) hq) i = line n A S i + n*w := by
    unfold slopes
    rw [reduced_eq,reduced_eq]
    have hp : (0:ℤ) < q := h.qpos
    unfold w M
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hp]
      linarith only [hz]
    rw [Int.le_ediv_iff_mul_le hp]
    linarith only [hz,hp]
  rw [he,Int.add_mul_emod_self_left]

lemma line_mono (h : Stage n q R A t T X S) (i : ZMod n) (hi : i ≠ 0) :
    line n A S (i-1) ≤ line n A S i := by
  have hc := suc_cases (i-1)
  rw [sub_add_cancel] at hc
  have hp : i.val ≠ 0 := (ZMod.val_eq_zero i).not.mpr hi
  obtain ⟨he,hv⟩ := hc.resolve_right (fun e => hp e.2)
  have hq : (i.val:ℤ) = ((i-1).val:ℤ) + 1 := by exact_mod_cast hv
  have hs := (h.slope _ (show (0:ℤ) < i.val by omega)).2.2
  have ha := h.apos
  unfold line
  rw [ite_eq_right he.ne,← hq]
  split <;> omega

lemma line_range (h : Stage n q R A t T X S) (ht : 0 ≤ t) (i j : ZMod n) :
    line n A S i-line n A S j ≤ (t+1)*n := by
  have hi := (h.slope _ (show (0:ℤ) < i.val+1 by omega)).2.1
  have hj := (h.slope _ (show (0:ℤ) < j.val+1 by omega)).1
  have hu : t*((i.val:ℤ)+1) ≤ t*n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast i.val_lt) ht
  have ha := h.apos
  have hw := Int.le_of_dvd h.pos h.divA
  unfold line
  split_ifs <;> linarith only [hi,hj,hu,ha,hw,h.pos]

lemma falls_le (h : Stage n q R A t T X S) (hq : 0 < q)
    {u : ℕ} (hu : t+1=(u:ℤ)) (ht : 0 ≤ t) :
    falls (reduced (raw n X) hq) ≤ u := by
  let Y := reduced (raw n X) hq
  let F := line n A S
  have e : (∑ i, due F i) = (n:ℤ)+falls Y := by
    rw [bill,← count Y]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold descent Y F
    rw [reduced_line h hq,reduced_line h hq]
  have hcost (i : ZMod n) : due F i ≤ ((1+(if i=0 then u else 0) : ℕ):ℤ) := by
    rw [due_le]
    by_cases hi : i = 0
    · rw [ite_eq_left hi,Nat.cast_add,Nat.cast_one,← hu]
      exact by unfold F; linarith only [line_range h ht (i-1) i]
    · rw [ite_eq_right hi,Nat.add_zero,Nat.cast_one]
      exact by unfold F; linarith only [line_mono h i hi]
  have hp := sum_le_sum (s:=univ) (fun i _ => hcost i)
  rw [e,← Nat.cast_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_one,sum_ite_eq',ite_eq_left (mem_univ _)] at hp
  change falls Y ≤ u
  simp only [Nat.cast_id,Nat.cast_add] at hp
  exact_mod_cast (le_of_add_le_add_left hp)

lemma optimal_word (hn : 2 ≤ n) (hq : Largest n q) :
    ∃ Y : Placement n q, Clear Y 1 ∧ falls Y ≤ n.primeFactors.card := by
  obtain ⟨A,T,X,S,h⟩ := primes hn hq
  have hp := card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  exact ⟨_,word_clear h hq.1.pos,falls_le h hq.1.pos (by omega) (by omega)⟩

theorem solution : ScanStairTarget := by
  intro n _ hn q hq
  obtain ⟨Y,hc,hd⟩ := optimal_word (by omega : 2 ≤ n) hq
  refine ⟨⟨Y,hc,hd⟩,fun K hK ε h₀ he => ⟨needed hn hq he K,?_⟩⟩
  intro h
  apply clear_fits hn h₀ he hq.1.pos (p:=1)
  · rw [Nat.cast_one]; linarith only [h]
  · exact ⟨Y,hc,by unfold budget at hK; omega⟩

end ScanStair
