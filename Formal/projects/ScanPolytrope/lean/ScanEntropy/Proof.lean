module

public import ScanEntropy.Target
public import CriticalScan.Proof
import Mathlib.Tactic

@[expose] public section

namespace ScanEntropy
open Finset OutletScan CriticalScan

set_option maxHeartbeats 1200000

/-! ## Integer convex profiles and their duality -/

abbrev Curve := ℤ → ℤ
def slope (F : Curve) (i : ℤ) := F (i+1) - F i
def bend (F : Curve) (i : ℤ) := F (i+1) - 2*F i + F (i-1)

structure Profile (p q : ℕ) (c : ℤ) (F : Curve) : Prop where
  nonneg : ∀ i, 0 ≤ bend F i
  shift : ∀ i, F (i+p) = F i + q*i + c

variable {p q : ℕ} {c : ℤ} {F G : Curve}

noncomputable def dual (F : Curve) (s : ℤ) : ℤ := by
  classical
  exact if h : ∃ i : ℤ, ∀ j : ℤ, s*j-F j ≤ s*i-F i then
    s*h.choose-F h.choose else 0

lemma Profile.mono (h : Profile p q c F) : Monotone (slope F) := by
  apply monotone_int_of_le_succ
  intro i
  have e := h.nonneg (i+1)
  simp only [bend,add_sub_cancel_right] at e
  unfold slope
  omega

lemma Profile.slope_shift (h : Profile p q c F) (i : ℤ) :
    slope F (i+p) = slope F i + q := by
  rw [slope,show i+p+1=i+1+p by ring,h.shift,h.shift,slope]
  ring

lemma Profile.support (h : Profile p q c F) {s i : ℤ}
    (ha : slope F (i-1) ≤ s) (hb : s ≤ slope F i) :
    ∀ j : ℤ, s*j-F j ≤ s*i-F i := by
  have plus (k : ℕ) : s*(i+k)-F (i+k) ≤ s*i-F i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := hb.trans (h.mono (show i ≤ i+k by omega))
      unfold slope at he
      rw [Nat.cast_succ,← add_assoc]
      linarith
  have minus (k : ℕ) : s*(i-k)-F (i-k) ≤ s*i-F i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := (h.mono (show i-k-1 ≤ i-1 by omega)).trans ha
      rw [slope,sub_add_cancel] at he
      rw [Nat.cast_succ,← sub_sub]
      linarith
  intro j
  rcases le_total i j with hj|hj
  · simpa only [show i+((j-i).toNat:ℤ) = j by omega] using plus (j-i).toNat
  · simpa only [show i-((i-j).toNat:ℤ) = j by omega] using minus (i-j).toNat

variable [NeZero q]

lemma Profile.exposed (h : Profile p q c F) (s : ℤ) :
    ∃ i : ℤ, ∀ j : ℤ, s*j-F j ≤ s*i-F i := by
  have hq : 0 < q := NeZero.pos q
  have hu : ∃ i, s ≤ slope F i := by
    by_contra! hh
    obtain ⟨b,⟨i,hi⟩,hb⟩ := Int.exists_greatest_of_bdd
      (P:=fun z => ∃ i, slope F i=z)
      ⟨s,fun z ⟨i,hi⟩ => hi ▸ (hh i).le⟩ ⟨_,0,rfl⟩
    have he := hb _ ⟨i+p,rfl⟩
    rw [h.slope_shift] at he
    omega
  have hl : ∃ i, slope F i < s := by
    by_contra! hh
    obtain ⟨b,⟨i,hi⟩,hb⟩ := Int.exists_least_of_bdd
      (P:=fun z => ∃ i, slope F i=z)
      ⟨s,fun z ⟨i,hi⟩ => hi ▸ hh i⟩ ⟨_,0,rfl⟩
    have he := hb _ ⟨i-p,rfl⟩
    have ht := h.slope_shift (i-p)
    rw [sub_add_cancel] at ht
    omega
  obtain ⟨k,hk⟩ := hl
  obtain ⟨i,hi,hm⟩ := Int.exists_least_of_bdd (P:=fun i => s ≤ slope F i)
    ⟨k,fun j hj => le_of_not_gt fun hj' => hk.not_ge (hj.trans (h.mono hj'.le))⟩ hu
  exact ⟨i,h.support (le_of_not_gt fun he => by have := hm (i-1) he.le; omega) hi⟩

lemma Profile.opt (h : Profile p q c F) (s : ℤ) :
    ∃ i, dual F s = s*i - F i ∧ ∀ j : ℤ, s*j-F j ≤ dual F s := by
  have he := h.exposed s
  rw [dual,dite_eq_left he]
  exact ⟨_,rfl,he.choose_spec⟩

lemma Profile.lower (h : Profile p q c F) (s i : ℤ) :
    s*i-F i ≤ dual F s := (h.opt s).choose_spec.2 i

lemma Profile.dual_profile (h : Profile p q c F) : Profile q p (p*q-c) (dual F) := by
  constructor
  · intro s
    obtain ⟨i,hi,_⟩ := h.opt s
    unfold bend
    linarith only [hi,h.lower (s+1) i,h.lower (s-1) i]
  · intro s
    apply le_antisymm
    · obtain ⟨i,hi,_⟩ := h.opt (s+q)
      have e := h.shift (i-p)
      rw [sub_add_cancel] at e
      linarith only [e,hi,h.lower s (i-p)]
    · obtain ⟨i,hi,_⟩ := h.opt s
      linarith only [hi,h.lower (s+q) (i+p),h.shift i]

variable [NeZero p]

lemma Profile.involution (h : Profile p q c F) : dual (dual F) = F := by
  funext i
  apply le_antisymm
  · obtain ⟨s,hs,_⟩ := h.dual_profile.opt i
    linarith only [hs,h.lower s i]
  · let s := slope F i
    obtain ⟨j,hj,_⟩ := h.opt s
    have he := h.support (h.mono (show i-1 ≤ i by omega)) le_rfl j
    change s*j-F j ≤ s*i-F i at he
    linarith only [he,hj,h.dual_profile.lower i s]

omit [NeZero p] in
lemma Profile.reverse (h : Profile p q c F) (hg : Profile p q c G)
    {u : ℚ} (e : ∀ i, (F i:ℚ) - G i ≤ u) (s : ℤ) :
    (dual G s:ℚ) - dual F s ≤ u := by
  obtain ⟨i,hi,_⟩ := hg.opt s
  have he : dual G s - dual F s ≤ F i - G i := by linarith only [hi,h.lower s i]
  exact le_trans (by exact_mod_cast he) (e i)

omit [NeZero p] in
lemma Profile.constant (h : Profile p q c F) (hg : Profile p q c G)
    {d : ℤ} (e : ∀ i, F i - G i = d) (s : ℤ) :
    dual G s - dual F s = d := by
  obtain ⟨i,hi,_⟩ := hg.opt s
  obtain ⟨j,hj,_⟩ := h.opt s
  apply le_antisymm
  · linarith only [hi,h.lower s i,e i]
  · linarith only [hj,hg.lower s j,e j]

omit [NeZero p] in
lemma periodic_val {α : Type} (f : ℤ → α) (h : ∀ i, f (i+q) = f i) (i : ℤ) :
    f ((i:ZMod q).val:ℤ) = f i := by
  have hh : Function.Periodic f (q:ℤ) := h
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (↑(i:ZMod q).val) i q).mp
    (by simp only [Int.cast_natCast,ZMod.natCast_zmod_val])
  have ht := hh.zsmul k ((i:ZMod q).val:ℤ)
  rw [zsmul_eq_mul,Int.cast_id,mul_comm,← hk,add_sub_cancel] at ht
  exact ht.symm

omit [NeZero q] in
lemma Profile.reduce (h : Profile p q c F) (hg : Profile p q c G) (i : ℤ) :
    F i - G i = F ((i:ZMod p).val) - G ((i:ZMod p).val) :=
  (periodic_val (fun j => F j-G j)
    (fun j => by rw [h.shift,hg.shift]; ring) i).symm

omit [NeZero q] in
lemma Profile.sum_bend (h : Profile p q c F) :
    (∑ i : ZMod p, bend F i.val) = q := by
  calc
    _ = ∑ k ∈ range p, bend F k := by
      symm
      apply sum_bij (fun (k : ℕ) _ => (k:ZMod p))
      · intros; exact mem_univ _
      · intro a ha b hb e
        simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val e
      · exact fun i _ => ⟨i.val,mem_range.mpr i.val_lt,ZMod.natCast_zmod_val _⟩
      · intro k hk
        rw [ZMod.val_natCast_of_lt (mem_range.mp hk)]
    _ = ∑ k ∈ range p,
        (slope F ((↑(k+1:ℕ):ℤ)-1) - slope F ((k:ℤ)-1)) := by
      apply sum_congr rfl
      intro k _
      rw [Nat.cast_succ,add_sub_cancel_right,slope,slope,sub_add_cancel,bend]
      ring
    _ = q := by
      rw [sum_range_sub (fun k => slope F ((k:ℤ)-1))]
      have he := h.slope_shift (-1)
      simp only [Nat.cast_zero,zero_sub]
      rw [show (p:ℤ)-1 = -1+p by ring,he]
      ring

/-! ## From a cyclic signal to a profile and back -/

variable {n K m : ℕ} [NeZero n] {x y : Load n} {a : ZMod n} {z : Vec n} {ε : ℚ}

def correction (n K : ℕ) (c t : ℤ) : ℚ :=
  ((K:ℚ)*t*((t:ℚ)-n)/2+c*t)/n

lemma correction_shift (K : ℕ) (c i : ℤ) :
    correction n K c (i+n) = correction n K c i + (K:ℚ)*i+c := by
  unfold correction
  push_cast
  field_simp [size_ne n]
  ring

omit [NeZero n] in
lemma correction_bend (K : ℕ) (c i : ℤ) :
    correction n K c (i+1) - 2*correction n K c i + correction n K c (i-1) =
      (K:ℚ)/n := by
  unfold correction
  push_cast
  ring

def elevated (x : Load n) (i : ℤ) : ℚ :=
  scan x i - scan x 0 + correction n (units x) (-(label x).val) i

lemma elevation_bend (hn : 3 ≤ n) (x : Load n) (i : ℤ) :
    elevated x (i+1) - 2*elevated x i + elevated x (i-1) = x i := by
  have h := scan_lap hn x i
  unfold lap at h
  unfold elevated
  rw [Int.cast_add,Int.cast_sub,Int.cast_one]
  linarith only [h,correction_bend (n:=n) (units x) (-(label x).val) i]

lemma elevation_int (hn : 3 ≤ n) (x : Load n) (i : ℤ) :
    ∃ t : ℤ, elevated x i = t := by
  have he : elevated x 0 = 0 := by simp [elevated,correction]
  have h₁ : ∃ t : ℤ, elevated x 1 = t := by
    obtain ⟨t,ht⟩ := step_base hn x 0
    refine ⟨t,?_⟩
    simp [elevated,correction,base] at ht ⊢
    rw [ht]
    ring
  suffices ha : ∀ u : ℤ, ∃ s t : ℤ, elevated x u = s ∧ elevated x (u+1) = t by
    obtain ⟨s,_,hs,_⟩ := ha i
    exact ⟨_,hs⟩
  intro u
  induction u using Int.induction_on with
  | zero =>
    obtain ⟨t,ht⟩ := h₁
    exact ⟨0,t,by simpa,by simpa using ht⟩
  | succ k ih =>
    obtain ⟨s,t,hs,ht⟩ := ih
    refine ⟨t,2*t-s+x ((k:ℤ)+1),ht,?_⟩
    have hb := elevation_bend hn x ((k:ℤ)+1)
    rw [add_sub_cancel_right] at hb
    push_cast at hb ⊢
    linarith
  | pred k ih =>
    obtain ⟨s,t,hs,ht⟩ := ih
    refine ⟨2*s-t+x (-(k:ℤ)),s,?_,by rw [sub_add_cancel]; exact hs⟩
    have hb := elevation_bend hn x (-(k:ℤ))
    push_cast at hb ⊢
    linarith

noncomputable def liftSignal (x : Load n) (i : ℤ) : ℤ := ⌊elevated x i⌋

lemma lift_eq (hn : 3 ≤ n) (x : Load n) (i : ℤ) :
    (liftSignal x i:ℚ) = elevated x i := by
  obtain ⟨t,ht⟩ := elevation_int hn x i
  simp [liftSignal,ht]

lemma lift_bend (hn : 3 ≤ n) (x : Load n) (i : ℤ) :
    bend (liftSignal x) i = x i := by
  have h := elevation_bend hn x i
  simp only [← lift_eq hn] at h
  unfold bend
  exact_mod_cast h

lemma lift_profile (hn : 3 ≤ n) (hx : units x = K) (ha : label x = a) :
    Profile n K (-(a.val:ℤ)) (liftSignal x) := by
  subst K a
  constructor
  · intro i
    rw [lift_bend hn]
    omega
  · intro i
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [lift_eq hn,lift_eq hn,elevated,elevated,correction_shift]
    simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero,Int.cast_neg]
    ring

def source (n : ℕ) [NeZero n] (F : Curve) : Load n :=
  fun i => (bend F i.val).toNat

lemma Profile.source_mass (h : Profile n K c F) : units (source n F) = K := by
  apply Int.ofNat_inj.mp
  unfold units source
  rw [Nat.cast_sum]
  simp only [Int.toNat_of_nonneg (h.nonneg _)]
  exact h.sum_bend

lemma Profile.source_hit (h : Profile n K c F) (i : ℤ) :
    (source n F i:ℤ) = bend F i := by
  unfold source
  rw [Int.toNat_of_nonneg (h.nonneg _)]
  apply periodic_val (bend F) _ i
  intro j
  rw [bend,show j+n+1=j+1+n by ring,show j+n-1=j-1+n by ring,h.shift,h.shift,h.shift,bend]
  ring

lemma Profile.signal (h : Profile n K c F) (hg : Profile n K c G)
    (hn : 3 ≤ n) :
    ∃ x : Load n, units x = K ∧ label x = label (source n G) ∧
      ∃ d : ℚ, ∀ i : ℤ, scan x i = scan (source n G) i + (F i - G i : ℤ) + d := by
  let v : Vec n := fun j => (F j.val-G j.val : ℤ)
  have ev (i : ℤ) : v i = (F i-G i : ℤ) := by
    unfold v
    exact congrArg Int.cast (h.reduce hg i).symm
  have hc : Change v 0 := by
    intro i j
    refine ⟨(n:ℤ)*((F i.val-G i.val)-(F j.val-G j.val)),?_,?_⟩
    · simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,v]
    · simp
  have hp (i : ZMod n) : lap v i ≤ source n G i := by
    suffices he : ∀ t : ℤ, lap v t ≤ source n G t by
      simpa using he i.val
    intro t
    have he : (0:ℤ) ≤ bend F t := h.nonneg t
    have e : 2*(F t-G t)-(F (t+1)-G (t+1))-(F (t-1)-G (t-1)) ≤ (source n G t:ℤ) := by
      rw [hg.source_hit]
      unfold bend at he ⊢
      omega
    have er := ev (t+1)
    have el := ev (t-1)
    rw [Int.cast_add,Int.cast_one] at er
    rw [Int.cast_sub,Int.cast_one] at el
    rw [lap,ev t,er,el]
    exact_mod_cast e
  obtain ⟨x,hx,hl,d,hd⟩ := realize hn _ hc hp
  exact ⟨x,hx.trans hg.source_mass,sub_eq_zero.mp hl,d,fun i => by rw [hd,ev]⟩

/-! ## Uniform bounds in one residue -/

lemma row_parts (hx : x ∈ row K z ε a) :
    x ∈ candidates K z ε ∧ label x = a := (mem_filter.mp hx)

noncomputable def score (x : Load n) : Curve := dual (liftSignal x)

lemma score_profile (hn : 3 ≤ n) (hx : x ∈ row K z ε a) [NeZero K] :
    Profile K n (n*K-(-(a.val:ℤ))) (score x) :=
  (lift_profile hn (mass (row_parts hx).1) (row_parts hx).2).dual_profile

noncomputable def off (z : Vec n) (x : Load n) : ℚ :=
  res z x (pick z x) - scan x 0

variable [NeZero K]

lemma score_bound (hn : 3 ≤ n) (hx : x ∈ row K z ε a)
    (hy : y ∈ row K z ε a) (s : ℤ) :
    ((score x s:ℚ) + off z x) - (score y s + off z y) ≤ 2*ε := by
  obtain ⟨hx',ex⟩ := row_parts hx
  obtain ⟨hy',ey⟩ := row_parts hy
  have mx := mass hx'
  have my := mass hy'
  have hu (i : ℤ) : (liftSignal y i:ℚ)-liftSignal x i ≤ 2*ε+off z y-off z x := by
    rw [lift_eq hn,lift_eq hn,elevated,elevated,mx,my,ex,ey]
    have ub := crest_iff.mp (pick_mem z y) (i:ZMod n)
    have lb := bound hx' (pick z x) i
    unfold off res
    unfold res at ub lb
    linarith
  have h := (lift_profile hn my ey).reverse (lift_profile hn mx ex) hu s
  unfold score
  linarith

lemma score_inj (hn : 3 ≤ n) (hx : x ∈ row K z ε a) (hy : y ∈ row K z ε a)
    {d : ℤ} (he : ∀ s : ZMod K, score x s.val - score y s.val = d) :
    x = y := by
  have ex := lift_profile hn (mass (row_parts hx).1) (row_parts hx).2
  have ey := lift_profile hn (mass (row_parts hy).1) (row_parts hy).2
  have ea : ∀ t : ℤ, dual (liftSignal x) t - dual (liftSignal y) t = d :=
    fun t => (ex.dual_profile.reduce ey.dual_profile t).trans (he _)
  have h := ex.dual_profile.constant ey.dual_profile ea
  rw [ex.involution,ey.involution] at h
  funext i
  suffices ht : ∀ t : ℤ, x t = y t by simpa using ht i.val
  intro t
  have eq : bend (liftSignal x) t = bend (liftSignal y) t := by
    unfold bend
    linarith only [h t,h (t+1),h (t-1)]
  rw [lift_bend hn,lift_bend hn] at eq
  exact_mod_cast eq

lemma strict_row (hn : 3 ≤ n) (he : ε < 1/2) (a : ZMod n) :
    (row K z ε a).card ≤ K := by
  let A := row K z ε a
  rcases A.eq_empty_or_nonempty with hA|hA
  · change A.card ≤ K
    simp [hA]
  let v (x : Load n) (s : ZMod K) := (score x s.val:ℚ) + off z x
  have hc (s : ZMod K) : ∃ c : ℚ, ∀ x ∈ A, 0 ≤ v x s-c ∧ v x s-c < 1 := by
    obtain ⟨y,hy,hm⟩ := exists_min_image A (fun x => v x s) hA
    refine ⟨v y s,fun x hx => ⟨sub_nonneg.mpr (hm x hx),?_⟩⟩
    exact (score_bound hn hx hy _).trans_lt (by linarith)
  choose c hc using hc
  let t (x : Load n) (s : ZMod K) := v x s-c s
  have ht (x : Load n) : ∃ s : ZMod K, ∀ j, t x j ≤ t x s := by
    obtain ⟨s,_,hs⟩ := exists_max_image univ (t x) univ_nonempty
    exact ⟨s,fun j => hs j (mem_univ _)⟩
  choose f hf using ht
  apply le_trans (b:=(univ : Finset (ZMod K)).card) _ (by simp [ZMod.card])
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro x hx y hy h
  apply score_inj hn hx hy (d:=score x (f x).val-score y (f x).val)
  intro s
  have e₁ := hf x s
  have e₂ := hf y s
  rw [← h] at e₂
  have e₃ := hc s x hx
  have e₄ := hc s y hy
  have e₅ := hc (f x) x hx
  have e₆ := hc (f x) y hy
  unfold t at e₁ e₂
  have lo : -1 < (t x s-t x (f x)) - (t y s-t y (f x)) := by
    unfold t; linarith
  have hi : (t x s-t x (f x)) - (t y s-t y (f x)) < 1 := by
    unfold t; linarith
  let b := score x s.val-score y s.val-(score x (f x).val-score y (f x).val)
  have eb : (b:ℚ) = (t x s-t x (f x)) - (t y s-t y (f x)) := by
    unfold b t v
    push_cast
    ring
  rw [← eb] at lo hi
  have l : -1 < b := by exact_mod_cast lo
  have r : b < 1 := by exact_mod_cast hi
  unfold b at l r
  omega

abbrev Word (K m : ℕ) := ZMod K → Fin (m+1)

def bump (u : ZMod K → Fin m) : Word K m := fun s => (u s).succ

def words (K m : ℕ) [NeZero K] : Finset (Word K m) :=
  univ \ (univ : Finset (ZMod K → Fin m)).image bump

lemma word_iff (u : Word K m) : u ∈ words K m ↔ ∃ s, (u s).val=0 := by
  simp only [words,mem_sdiff,mem_univ,true_and,mem_image]
  constructor
  · intro h
    by_contra! hn
    let v : ZMod K → Fin m := fun s => ⟨(u s).val-1,by have := hn s; omega⟩
    apply h
    refine ⟨v,?_⟩
    funext s
    apply Fin.ext
    change (u s).val-1+1 = (u s).val
    have := hn s
    omega
  · rintro ⟨s,hs⟩ ⟨v,rfl⟩
    simp [bump] at hs

lemma word_count (K m : ℕ) [NeZero K] : (words K m).card = capacity K m := by
  have he : Function.Injective (@bump K m) := by
    intro f g h
    funext i
    exact Fin.succ_injective _ (congrFun h i)
  rw [words,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ he]
  simp [capacity,Word,ZMod.card]

def level (u : Word K m) (i : ℤ) : ℤ := (u i).val

lemma word_unique {u v : Word K m} (hu : u ∈ words K m) (hv : v ∈ words K m)
    {d : ℤ} (he : ∀ i : ℤ, level u i-level v i=d) : u=v := by
  obtain ⟨a,ha⟩ := (word_iff _).mp hu
  obtain ⟨b,hb⟩ := (word_iff _).mp hv
  have e (s : ZMod K) : ((u s).val:ℤ)-(v s).val=d := by
    simpa only [level,Int.cast_natCast,ZMod.natCast_zmod_val] using he s.val
  funext s
  apply Fin.ext
  have ea := e a
  have eb := e b
  have es := e s
  omega

lemma encode (hn : 3 ≤ n) (a : ZMod n) (m : ℕ)
    (hA : (row K z ((m:ℚ)/2) a).Nonempty) :
    ∃ f : Load n → Word K m,
      (∀ x ∈ row K z ((m:ℚ)/2) a, f x ∈ words K m) ∧
      Set.InjOn f ↑(row K z ((m:ℚ)/2) a) ∧
      (∀ x ∈ row K z ((m:ℚ)/2) a, ∀ y ∈ row K z ((m:ℚ)/2) a,
       ∃ d : ℤ, ∀ t : ℤ, score x t - score y t = level (f x) t - level (f y) t + d) := by
  let A := row K z ((m:ℚ)/2) a
  let cost (x : Load n) (s : ZMod K) : ℤ := score x s.val + ⌊off z x⌋
  have hc (s : ZMod K) : ∃ c : ℤ, ∀ x ∈ A, 0 ≤ cost x s-c ∧ cost x s-c ≤ m := by
    obtain ⟨y,hy,hm⟩ := exists_min_image A (fun x => cost x s) hA
    refine ⟨cost y s,fun x hx => ⟨sub_nonneg.mpr (hm x hx),?_⟩⟩
    have hu := score_bound hn hx hy s.val
    have h : (cost x s:ℚ) - cost y s < (m:ℚ)+1 := by
      unfold cost
      rw [Int.cast_add,Int.cast_add]
      linarith only [hu,Int.floor_le (off z x),Int.lt_floor_add_one (off z y)]
    have e : cost x s-cost y s < (m:ℤ)+1 := by exact_mod_cast h
    omega
  choose c hc using hc
  have make (x : Load n) (hx : x ∈ A) :
      ∃ u ∈ words K m, ∃ d : ℤ,
        ∀ s : ZMod K, score x s.val = (u s).val + c s + d := by
    let v (s : ZMod K) := cost x s - c s
    obtain ⟨b,_,hb⟩ := exists_min_image univ v univ_nonempty
    have hv (s) : 0 ≤ v s ∧ v s ≤ m := hc s x hx
    have hw (s) : v b ≤ v s := hb s (mem_univ _)
    let u : Word K m := fun s => ⟨(v s-v b).toNat,by
      have := (hv s).2
      have := (hv b).1
      omega⟩
    refine ⟨u,(word_iff _).mpr ⟨b,by simp [u]⟩,v b - ⌊off z x⌋,?_⟩
    intro s
    change score x s.val = ((v s-v b).toNat:ℤ) + c s + _
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hw s))]
    unfold v cost
    ring
  choose! f hf d hd using make
  refine ⟨f,hf,?_,?_⟩
  · intro x hx y hy hxy
    apply score_inj hn hx hy (d:=d x-d y)
    intro s
    rw [hd x hx,hd y hy,hxy]
    ring
  · intro x hx y hy
    refine ⟨d x-d y,fun t => ?_⟩
    rw [(score_profile hn hx).reduce (score_profile hn hy),
      hd x hx,hd y hy,level,level]
    ring

lemma row_bound (hn : 3 ≤ n) (m : ℕ) (a : ZMod n) :
    (row K z ((m:ℚ)/2) a).card ≤ capacity K m := by
  rw [← word_count]
  rcases (row K z ((m:ℚ)/2) a).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨f,hf,hi,_⟩ := encode hn a m h
  exact card_le_card_of_injOn f hf hi

def blank (K m : ℕ) : Word K m := fun _ => 0

lemma blank_mem (K m : ℕ) [NeZero K] : blank K m ∈ words K m :=
  (word_iff _).mpr ⟨0,rfl⟩

def pulse (s : ZMod K) (m : ℕ) : Word K m := fun j =>
  if j=s then ⟨m,by omega⟩ else 0

lemma equality_size (hn : 3 ≤ n) (hk : 2 ≤ K)
    (he : (row K z ((m:ℚ)/2) a).card = capacity K m) :
    2*m*K ≤ n := by
  let A := row K z ((m:ℚ)/2) a
  have hA : A.Nonempty := by
    apply card_pos.mp
    rw [show A.card = capacity K m from he,← word_count]
    exact card_pos.mpr ⟨_,blank_mem K m⟩
  obtain ⟨f,hf,hi,hs⟩ := encode hn a m hA
  have full : words K m = A.image f := by
    symm
    apply eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    rw [card_image_of_injOn hi,word_count]
    exact he.ge
  obtain ⟨b,hb,eb⟩ := mem_image.mp (full ▸ blank_mem K m : blank K m ∈ A.image f)
  have : Fact (1 < K) := ⟨hk⟩
  have lower (s : ZMod K) : (2:ℤ)*m ≤ bend (score b) s.val := by
    have hp : s+1 ≠ s := by simp
    have hm : s-1 ≠ s := by simp
    have hu : pulse s m ∈ A.image f := by
      rw [← full]
      exact (word_iff _).mpr ⟨s+1,by simp [pulse,hp]⟩
    obtain ⟨x,hx,ex⟩ := mem_image.mp hu
    obtain ⟨d,hd⟩ := hs x hx b hb
    have ht := hd s.val
    have hl := hd ((s.val:ℤ)-1)
    have hr := hd ((s.val:ℤ)+1)
    simp only [ex,eb,level,blank,pulse,Int.cast_natCast,ZMod.natCast_zmod_val,
      Int.cast_sub,Int.cast_add,Int.cast_one,hm,hp,ite_true,ite_false,Fin.val_zero,
      Nat.cast_zero] at ht hl hr
    have hc := (score_profile hn hx).nonneg s.val
    unfold bend at hc ⊢
    linarith only [ht,hl,hr,hc]
  have e := sum_le_sum (s:=univ) (fun s _ => lower s)
  rw [(score_profile hn hb).sum_bend,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_comm (K:ℤ)] at e
  exact_mod_cast e

/-! ## Attaining the bound by an integer convex profile -/

def triangle (K : ℕ) (i : ℤ) := K*i*(i-1)/2

lemma triangle_step (K : ℕ) (i : ℤ) : triangle K (i+1) = triangle K i + K*i := by
  unfold triangle
  rw [show (K:ℤ)*(i+1)*(i+1-1) = K*i*(i-1)+(K*i)*2 by ring,
    Int.add_mul_ediv_right _ _ (by decide)]

lemma triangle_profile (K : ℕ) : Profile 1 K 0 (triangle K) := by
  constructor
  · intro i
    have h := triangle_step K (i-1)
    rw [sub_add_cancel] at h
    rw [bend,triangle_step]
    linarith
  · intro i
    simp [triangle_step]

noncomputable def baseCurve (K n m : ℕ) (t : ℤ) : ℤ :=
  m*t^2 + ((n:ℤ)-2*m*K) * dual (triangle K) t

omit [NeZero n] in
lemma base_properties (hsize : 2*m*K ≤ n) :
    ∃ c, Profile K n c (baseCurve K n m) ∧
      ∀ s, (2:ℤ)*m ≤ bend (baseCurve K n m) s := by
  have hr : (0:ℤ) ≤ n-2*m*K := sub_nonneg.mpr (by exact_mod_cast hsize)
  have hd := (triangle_profile K).dual_profile
  have h (s : ℤ) : (2:ℤ)*m ≤ bend (baseCurve K n m) s := by
    have e := mul_nonneg hr (hd.nonneg s)
    unfold bend at e ⊢
    unfold baseCurve
    linarith
  refine ⟨(m:ℤ)*K^2+((n:ℤ)-2*m*K)*K,⟨fun s => le_trans (by positivity) (h s),?_⟩,h⟩
  intro i
  unfold baseCurve
  rw [hd.shift]
  push_cast
  ring

def overlay (F : Curve) (u : Word K m) (t : ℤ) := F t + level u t

omit [NeZero n] [NeZero K] in
lemma overlay_profile (h : Profile K n c F)
    (h₂ : ∀ s, (2:ℤ)*m ≤ bend F s) (u : Word K m) :
    Profile K n c (overlay F u) := by
  constructor
  · intro s
    have ht : ∀ i, 0 ≤ level u i ∧ level u i ≤ m := by
      intro i
      unfold level
      omega
    have hb := h₂ s
    unfold bend at hb
    unfold bend overlay
    linarith only [hb,(ht (s+1)).1,(ht (s-1)).1,(ht s).2]
  · intro i
    simp only [overlay,h.shift,level,Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero]
    ring

lemma sharp_witness (hn : 3 ≤ n) (hsize : 2*m*K ≤ n) :
    ∃ b : Load n, units b = K ∧
      (row K (scan b) ((m:ℚ)/2) (label b)).card = capacity K m := by
  obtain ⟨c,hf,hh⟩ := base_properties hsize
  let F := baseCurve K n m
  let b := source n (dual F)
  have hp (u : Word K m) := overlay_profile hf hh u
  have choose_load (u : Word K m) :
      ∃ x : Load n, units x = K ∧ label x = label b ∧
        ∃ d : ℚ, ∀ i : ℤ, scan x i = scan b i + (dual (overlay F u) i - dual F i : ℤ) + d :=
    (hp u).dual_profile.signal hf.dual_profile hn
  choose f hfm hfl d hd using choose_load
  refine ⟨b,hf.dual_profile.source_mass,le_antisymm (row_bound hn _ _) ?_⟩
  rw [← word_count]
  apply card_le_card_of_injOn f
  · intro u _
    apply mem_filter.mpr
    refine ⟨(mem_list _ _ _ _).mpr ⟨hfm u,(fits_iff _ _ _).mpr ?_⟩,hfl u⟩
    have low (i : ℤ) : (F i:ℚ)-overlay F u i ≤ 0 := by
      unfold overlay level
      push_cast
      linarith [Nat.cast_nonneg (α:=ℚ) (u i).val]
    have high (i : ℤ) : (overlay F u i:ℚ)-F i ≤ m := by
      unfold overlay level
      push_cast
      have e : ((u i).val:ℚ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (u i).isLt
      linarith
    have bound' (i : ℤ) :
        d u-m ≤ scan (f u) i-scan b i ∧ scan (f u) i-scan b i ≤ d u := by
      rw [hd,Int.cast_sub]
      have lo := hf.reverse (hp u) low i
      have hi := (hp u).reverse hf high i
      unfold F at *
      constructor <;> linarith
    intro i j
    have ei := (bound' i.val).2
    have ej := (bound' j.val).1
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at ei ej
    linarith
  · intro u hu v hv e
    let r (i : ℤ) := dual (overlay F u) i - dual (overlay F v) i
    have he (i : ℤ) : (r i:ℚ) = d v - d u := by
      have h := hd u i
      have k := hd v i
      rw [e,Int.cast_sub] at h
      rw [Int.cast_sub] at k
      unfold r
      rw [Int.cast_sub]
      linarith
    have ec (i : ℤ) : dual (overlay F u) i - dual (overlay F v) i = r 0 := by
      exact_mod_cast ((he i).trans (he 0).symm : (r i:ℚ) = r 0)
    have hc := (hp u).dual_profile.constant (hp v).dual_profile ec
    rw [(hp u).involution,(hp v).involution] at hc
    symm
    apply word_unique hv hu (d:=r 0)
    intro i
    have ht := hc i
    unfold overlay at ht
    linarith

/-! ## Controlling the number of residues by energy -/

def energy (v : Vec n) := ∑ i, (v (i+1)-v i)^2

lemma energy_green (v : Vec n) (u : ℚ) :
    energy v = ∑ i, (v i-u)*lap v i := by
  let f : Vec n := fun i => (v i-u)*(v i-v (i-1))
  let g : Vec n := fun i => (v i-u)*(v i-v (i+1))
  calc
    energy v = ∑ i, (f (i+1)+g i) := by
      apply sum_congr rfl
      intro i _
      unfold f g
      rw [add_sub_cancel_right]
      ring
    _ = ∑ i, (f i+g i) := by rw [sum_add_distrib,sum_shift,sum_add_distrib]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      unfold f g lap
      ring

omit [NeZero K] in
lemma energy_upper (hn : 3 ≤ n) (hx : x ∈ candidates K z ε)
    (hy : y ∈ candidates K z ε) (he : 2*ε ≤ m) :
    energy (fun i => scan x i-scan y i) ≤ (2:ℚ)*m*K := by
  let v : Vec n := fun i => scan x i - scan y i
  obtain ⟨p,_,hp⟩ := exists_min_image univ v univ_nonempty
  change energy v ≤ _
  rw [energy_green v (v p)]
  calc
    _ ≤ ∑ i, (2:ℚ)*m*y i := by
      apply sum_le_sum
      intro i _
      have ex := scan_lap hn x i
      have ey := scan_lap hn y i
      rw [mass hx] at ex
      rw [mass hy] at ey
      have ev : lap v i = (y i:ℚ)-x i := by
        unfold lap at ex ey
        unfold lap v
        linarith
      have hl := sub_nonneg.mpr (hp i (mem_univ _))
      have hu : v i-v p ≤ (2:ℚ)*m := by
        have ha := bound hx i p
        have hb := bound hy p i
        unfold res at ha hb
        unfold v
        linarith
      rw [ev,mul_sub]
      exact le_trans (sub_le_self _ (mul_nonneg hl (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
    _ = _ := by rw [← mul_sum,← Nat.cast_sum,← units,mass hy]

lemma energy_lower {v : Vec n} (hc : Change v a) :
    (a.val:ℚ)*((n:ℚ)-a.val) ≤ (n:ℚ) * energy v := by
  let d : Vec n := fun i => v (i+1)-v i
  let r : ℚ := a.val
  have he (i : ZMod n) : 0 ≤ ((n:ℚ)*d i-r)*((n:ℚ)*d i-r+n) := by
    obtain ⟨k,hk,ek⟩ := hc (i+1) i
    simp only [add_sub_cancel_left,one_mul] at ek
    have eq : ((k-(a.val:ℤ):ℤ):ZMod n) = 0 := by
      rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,ek,sub_self]
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp eq
    have eb : (n:ℚ)*d i-r = (n:ℚ)*j := by
      unfold d r
      rw [hk]
      exact_mod_cast hj
    rw [eb]
    rcases le_or_gt 0 j with e|e
    · have hj' : (0:ℚ) ≤ j := by exact_mod_cast e
      positivity
    · have hj' : (j:ℚ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have h := mul_le_mul_of_nonneg_left hj' (size_pos n).le
      apply mul_nonneg_of_nonpos_of_nonpos <;> linarith [size_pos n]
  have e : ∑ i, (n:ℚ)^2*(d i)^2 + ∑ i, (n:ℚ)*(n-2*r)*d i +
      ∑ _i : ZMod n, r*(r-n) ≥ (0:ℚ) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_nonneg
    intro i _
    linarith only [he i]
  have ed : (∑ i, d i) = 0 := by
    simp only [d,sum_sub_distrib,sum_shift,sub_self]
  rw [← mul_sum,← mul_sum,ed,mul_zero,add_zero,sum_const_site] at e
  change r*((n:ℚ)-r) ≤ (n:ℚ) * ∑ i, (d i)^2
  apply (mul_le_mul_iff_right₀ (size_pos n)).mp
  linarith only [e]

omit [NeZero K] in
lemma label_short (hn : 3 ≤ n) (hx : x ∈ candidates K z ε)
    (hy : y ∈ candidates K z ε) (he : 2*ε ≤ m) :
    (label x-label y).val ≤ 4*m*K ∨ n-(label x-label y).val ≤ 4*m*K := by
  let a := label x-label y
  have el := energy_lower (scan_change hn ((mass hx).trans (mass hy).symm))
  have eu := mul_le_mul_of_nonneg_left (energy_upper hn hx hy he) (size_pos n).le
  have eb : (a.val:ℚ)*(n-a.val) ≤ (n:ℚ)*(2*m*K) := el.trans eu
  have ep := size_pos n
  rcases le_total (2*(a.val:ℚ)) n with h|h
  · left
    have et := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) a.val)
    have et' : (a.val:ℚ) ≤ 4*m*K := by
      apply (mul_le_mul_iff_right₀ ep).mp
      linarith only [et,eb]
    exact_mod_cast et'
  · right
    have ha : (a.val:ℚ) ≤ n := by exact_mod_cast a.val_lt.le
    have et := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha)
    have et' : (n:ℚ) ≤ 4*m*K+a.val := by
      apply (mul_le_mul_iff_right₀ ep).mp
      linarith only [et,eb]
    exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast et')

omit [NeZero K] in
lemma label_budget (hn : 3 ≤ n) (he : 2*ε ≤ m) :
    ((candidates K z ε).image label).card ≤ min n (8*m*K+1) := by
  apply le_min
  · simpa only [ZMod.card] using card_le_univ ((candidates K z ε).image label)
  rcases (candidates K z ε).eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  let S := (range (4*m*K+1)).image (fun i : ℕ => label b + i)
  let T := (range (4*m*K)).image (fun i : ℕ => label b - (i+1:ℕ))
  have hs : (candidates K z ε).image label ⊆ S ∪ T := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    let a := label x-label b
    rcases label_short hn hx hb he with h|h
    · apply mem_union_left
      exact mem_image.mpr ⟨a.val,mem_range.mpr (Nat.lt_succ_of_le h),
        by simp [a]⟩
    · apply mem_union_right
      have ha := a.val_lt
      change n-a.val ≤ _ at h
      refine mem_image.mpr ⟨n-a.val-1,mem_range.mpr (by omega),?_⟩
      rw [show n-a.val-1+1=n-a.val by omega,Nat.cast_sub ha.le,
        ZMod.natCast_self,ZMod.natCast_zmod_val]
      unfold a
      ring
  calc
    _ ≤ S.card+T.card := (card_le_card hs).trans (card_union_le _ _)
    _ ≤ (range (4*m*K+1)).card + (range (4*m*K)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by rw [card_range,card_range]; ring

omit [NeZero K] in
lemma global_bound (hn : 3 ≤ n) (he : 2*ε ≤ m) (B : ℕ)
    (hr : ∀ a, (row K z ε a).card ≤ B) :
    (candidates K z ε).card ≤ min n (8*m*K+1)*B := by
  calc
    _ = ∑ a ∈ (candidates K z ε).image label, (row K z ε a).card :=
      card_eq_sum_card_image label _
    _ ≤ ∑ _a ∈ (candidates K z ε).image label, B :=
      sum_le_sum (fun a _ => hr a)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right B (label_budget hn he)

theorem solution : ScanEntropyTarget := by
  intro n K _ _ hn
  constructor
  · intro ε he z
    have h := strict_row (K:=K) (z:=z) hn he
    refine ⟨h,?_⟩
    simpa only [mul_one] using global_bound hn (m:=1) (by push_cast; linarith) K h
  intro m _hm
  refine ⟨fun z => ?_,fun hk => ⟨?_,?_⟩,sharp_witness hn⟩
  · have h := row_bound (K:=K) (z:=z) hn m
    exact ⟨h,global_bound hn (m:=m) (by linarith) _ h⟩
  · rintro ⟨z,a,h⟩
    exact equality_size hn hk h
  · intro hsize
    obtain ⟨b,_,he⟩ := sharp_witness hn hsize
    exact ⟨_,_,he⟩

end ScanEntropy
