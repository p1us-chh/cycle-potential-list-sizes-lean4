module

public import OutletList.Target
import Mathlib.Tactic
import OutletScan.Proof
import RampFamily.Proof

@[expose] public section

namespace OutletList

open OutletScan Finset

variable {n m d K k : ℕ} [NeZero n] {ε : ℚ} {z : Vec n} {x y : Load n}

set_option maxHeartbeats 1000000

/-! ## Reading differences, centered representatives, and common data -/

def H (x y : Load n) (i : ZMod n) : ℚ := (n:ℚ)*(scan y i - scan x i)

def slope (x y : Load n) := label y - label x

lemma step (hn : 3 ≤ n) (h : units x = units y) (i t : ZMod n) :
    ∃ q : ℤ, H x y (i+t) - H x y i = q ∧ (q : ZMod n) = t * slope x y := by
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective t
  induction b with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨q,hq,eq⟩ := ih
    obtain ⟨u,hu⟩ := step_base hn x (i+b)
    obtain ⟨v,hv⟩ := step_base hn y (i+b)
    refine ⟨q + ((label y).val : ℤ) - (label x).val + n*(v-u),?_,?_⟩
    · unfold H at hq ⊢
      unfold base at hu hv
      rw [h] at hu
      simp only [Nat.cast_succ,← add_assoc,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
      field_simp [size_ne n] at hu hv
      linarith
    · push_cast
      simp only [ZMod.natCast_zmod_val,ZMod.natCast_self,eq,slope]
      ring

lemma width (hx : Fits x z ε) (hy : Fits y z ε) (i j : ZMod n) :
    H x y i - H x y j ≤ (n:ℚ)*(4*ε) := by
  have a := (fits_iff x z ε).mp hx j i
  have b := (fits_iff y z ε).mp hy i j
  rw [H,H,← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [a,b]) (size_pos n).le

structure Narrow (x y : Load n) : Prop where
  large : 3 ≤ n
  mass : units x = units y
  osc : ∀ i j, H x y i - H x y j < n

lemma narrow (hn : 3 ≤ n) (hm : units x = units y) (he : ε < 1/4)
    (hx : Fits x z ε) (hy : Fits y z ε) : Narrow x y := by
  refine ⟨hn,hm,fun i j => lt_of_le_of_lt (width hx hy i j) ?_⟩
  exact mul_lt_of_lt_one_right (size_pos n) (by linarith)

lemma Narrow.rise (h : Narrow x y) (i j : ZMod n) (hij : H x y i ≤ H x y j) :
    H x y j - H x y i = (((j-i)*slope x y).val : ℚ) := by
  obtain ⟨q,hq,eq⟩ := step h.large h.mass i (j-i)
  rw [add_sub_cancel] at hq
  have hlo : (0:ℚ) ≤ q := hq ▸ sub_nonneg.mpr hij
  have hhi : (q:ℚ) < n := hq ▸ h.osc j i
  have h0 : 0 ≤ q := by exact_mod_cast hlo
  have hu : q < (n:ℤ) := by exact_mod_cast hhi
  rw [hq,← eq]
  exact_mod_cast (ZMod.val_intCast q).trans (Int.emod_eq_of_lt h0 hu) |>.symm

lemma Narrow.center (h : Narrow x y) (a b : ZMod n)
    (ha : ∀ i, H x y a ≤ H x y i) (hb : ∀ i, H x y i ≤ H x y b) :
    H x y a + H x y b = 0 := by
  have hh (i : ZMod n) : H x y (a+b-i) + H x y i = H x y a + H x y b := by
    have hu := h.rise a (a+b-i) (ha _)
    rw [show a+b-i-a = b-i by abel] at hu
    linarith only [hu,h.rise i b (hb i)]
  have hz : (∑ i, H x y i) = 0 := by
    simp only [H,← mul_sum,sum_sub_distrib,scan_sum,h.mass,sub_self,mul_zero]
  have hs := sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,sum_reflect,hz,zero_add,sum_const_site] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left (size_ne n)

lemma joint (hn : 3 ≤ n) (he : ε < 1/4) (A : Finset (Load n))
    (hm : ∀ x ∈ A, units x = K) :
    (∃ z : Vec n, ∀ x ∈ A, Fits x z ε) ↔
      ∀ x ∈ A, ∀ y ∈ A, ∀ i, |scan y i - scan x i| ≤ 2*ε := by
  constructor
  · rintro ⟨z,hz⟩ x hx y hy i
    have h := narrow hn ((hm x hx).trans (hm y hy).symm) he (hz x hx) (hz y hy)
    obtain ⟨a,_,ha⟩ := exists_min_image univ (H x y) univ_nonempty
    obtain ⟨b,_,hb⟩ := exists_max_image univ (H x y) univ_nonempty
    have hc := h.center a b (fun j => ha j (mem_univ _)) (fun j => hb j (mem_univ _))
    have hw := width (hz x hx) (hz y hy) b a
    have lo := ha i (mem_univ _)
    have hi := hb i (mem_univ _)
    rw [abs_le]
    change H x y a ≤ H x y i at lo
    change H x y i ≤ H x y b at hi
    unfold H at lo hi hc hw
    constructor <;> apply (mul_le_mul_iff_right₀ (size_pos n)).mp <;>
      linarith only [hc,hw,lo,hi]
  · intro h
    rcases A.eq_empty_or_nonempty with rfl|ha
    · exact ⟨0,by simp⟩
    choose u hu hmax using
      fun i : ZMod n => exists_max_image A (fun x => scan x i) ha
    refine ⟨fun i => scan (u i) i - ε,fun x hx => ⟨0,fun i => ?_⟩⟩
    have h₁ : scan x i ≤ scan (u i) i := hmax i x hx
    have h₂ := (abs_le.mp (h x hx (u i) (hu i) i)).2
    simp only [add_zero,abs_le]
    constructor <;> linarith

lemma Narrow.move (h : Narrow x y) (i t : ZMod n) :
    let v := ((t*slope x y).val : ℚ)
    H x y (i+t) - H x y i = v ∨ H x y (i+t) - H x y i = v - n := by
  dsimp only
  by_cases a : H x y i ≤ H x y (i+t)
  · left
    simpa only [add_sub_cancel_left] using h.rise i (i+t) a
  · right
    have hb := h.rise (i+t) i (le_of_not_ge a)
    rw [show i-(i+t) = -t by abel,neg_mul] at hb
    have hz : t*slope x y ≠ 0 := by
      intro e
      simp [e] at hb
      linarith
    rw [ZMod.neg_val,ite_eq_right hz,Nat.cast_sub (t*slope x y).val_le] at hb
    linarith

lemma Narrow.fixed (h : Narrow x y) (t : ZMod n) (ht : t*slope x y = 0)
    (i : ZMod n) : H x y (i+t) = H x y i := by
  have hh := h.move i t
  simp only [ht,ZMod.val_zero,Nat.cast_zero] at hh
  rcases hh with e|e <;> linarith [h.osc i (i+t)]

/-! ## A common period forced by a pair with the smallest positive residue -/

structure Family (A : Finset (Load n)) (K : ℕ) (ε : ℚ) (z : Vec n) : Prop where
  large : 3 ≤ n
  small : ε < 1/4
  mass : ∀ x ∈ A, units x = K
  fits : ∀ x ∈ A, Fits x z ε

variable {A : Finset (Load n)}

lemma Family.pair (f : Family A K ε z) (hx : x ∈ A) (hy : y ∈ A) : Narrow x y :=
  narrow f.large ((f.mass _ hx).trans (f.mass _ hy).symm) f.small (f.fits _ hx) (f.fits _ hy)

lemma Family.separates (f : Family A K ε z) (hx : x ∈ A) (hy : y ∈ A)
    (h : label x = label y) : x = y := by
  have a := reconstruct f.large f.small (f.fits _ hx)
  have b := reconstruct f.large f.small (f.fits _ hy)
  rw [f.mass _ hx,h] at a
  rw [f.mass _ hy] at b
  exact a.symm.trans b

def Smallest (A : Finset (Load n)) (d : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ t : ZMod n, t*slope x y ≠ 0 → d ≤ (t*slope x y).val

lemma Family.anchor (f : Family A K ε z) (hc : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ t : ZMod n,
      0 < (t*slope x y).val ∧ Smallest A (t*slope x y).val := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hc
  have hs : slope x y ≠ 0 := fun h => hne (f.separates hx hy (sub_eq_zero.mp h).symm)
  let P (l : ℕ) := 0 < l ∧ ∃ x ∈ A, ∃ y ∈ A, ∃ t : ZMod n, (t*slope x y).val = l
  have ex : ∃ l, P l :=
    ⟨(slope x y).val,ZMod.val_pos.mpr hs,x,hx,y,hy,1,by rw [one_mul]⟩
  classical
  obtain ⟨hp,u,hu,v,hv,t,ht⟩ := Nat.find_spec ex
  refine ⟨u,hu,v,hv,t,ht.symm ▸ hp,?_⟩
  intro r hr s hsr w hw
  rw [ht]
  exact Nat.find_min' ex ⟨ZMod.val_pos.mpr hw,r,hr,s,hsr,w,rfl⟩

variable {t : ZMod n}

lemma Smallest.divides (g : Smallest A d) (hd : 0 < d)
    (hx : x ∈ A) (hy : y ∈ A) (ht : (t*slope x y).val = d)
    {u : ℕ} {p : ZMod n} (hu : (u:ZMod n) = p*slope x y) : d ∣ u := by
  have hlt := ZMod.val_lt (t*slope x y)
  rw [ht] at hlt
  have hd' : (d:ZMod n) = t*slope x y := by rw [← ht,ZMod.natCast_zmod_val]
  have he : ((u%d:ℕ) : ZMod n) = (p-t*(u/d:ℕ))*slope x y := by
    have q := congrArg (fun v : ℕ => (v:ZMod n)) (Nat.mod_add_div u d)
    simp only [Nat.cast_add,Nat.cast_mul,hu,hd'] at q
    linear_combination q
  have hr := Nat.mod_lt u hd
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have hv : ((p-t*(u/d:ℕ))*slope x y).val = u%d := by
    rw [← he,ZMod.val_natCast_of_lt (hr.trans hlt)]
  have hz := g x hx y hy (p-t*(u/d:ℕ)) (ZMod.val_pos.mp (hv.symm ▸ Nat.pos_of_ne_zero h))
  exact (not_le_of_gt hr) (hv ▸ hz)

lemma Smallest.cap (g : Smallest A d) (f : Family A K ε z) (hlt : d < n)
    (hx : x ∈ A) (hy : y ∈ A) (i j : ZMod n) :
    H x y i - H x y j ≤ (n:ℚ) - d := by
  have hd : (d:ℚ) < n := by exact_mod_cast hlt
  rcases le_total (H x y i) (H x y j) with hl|hr
  · linarith
  rw [(f.pair hx hy).rise j i hr]
  let r := (i-j)*slope x y
  change (r.val:ℚ) ≤ (n:ℚ) - d
  by_cases he : r = 0
  · simp only [he,ZMod.val_zero,Nat.cast_zero]; linarith
  have hh := g x hx y hy (-(i-j)) (by rw [neg_mul]; exact neg_ne_zero.mpr he)
  rw [neg_mul,ZMod.neg_val,ite_eq_right he] at hh
  change d ≤ n - r.val at hh
  have hu : r.val + d ≤ n := by have := r.val_lt; omega
  exact le_sub_iff_add_le.mpr (by exact_mod_cast hu)

lemma Smallest.extremes (g : Smallest A d) (f : Family A K ε z) (hd : 0 < d)
    (hx : x ∈ A) (hy : y ∈ A) (ht : (t*slope x y).val = d) :
    ∃ a b : ZMod n, H x y b - H x y a = (n:ℚ)-d ∧
      (∀ i, H x y a ≤ H x y i) ∧ (∀ i, H x y i ≤ H x y b) := by
  obtain ⟨b,_,hb⟩ := exists_max_image univ (H x y) univ_nonempty
  have hcap := g.cap f (ht ▸ (t*slope x y).val_lt) hx hy
  have hp : (0:ℚ) < d := by exact_mod_cast hd
  have ha : H x y b - H x y (b+t) = (n:ℚ)-d := by
    have e := (f.pair hx hy).move b t
    simp only [ht] at e
    rcases e with e|e <;> linarith [hb (b+t) (mem_univ _)]
  refine ⟨b+t,b,ha,fun i => ?_,fun i => hb i (mem_univ _)⟩
  linarith only [ha,hcap b i]

/-- A period of an extreme pair fixes every member. On the bottom fiber
of the extreme pair any third row lies below all its values on the top fiber.
If a period moves that row, its two opposite jumps require a full unit of
oscillation in the original scale. -/
lemma Smallest.common (g : Smallest A d) (f : Family A K ε z) (hd : 0 < d)
    (hx : x ∈ A) (hy : y ∈ A) (ht : (t*slope x y).val = d)
    (p : ZMod n) (hp : p*slope x y = 0) (u : Load n) (hu : u ∈ A) :
    p*slope x u = 0 := by
  obtain ⟨a,b,ha,_,_⟩ := g.extremes f hd hx hy ht
  let C := univ.filter fun i => H x y i = H x y a
  let D := univ.filter fun i => H x y i = H x y b
  have hC : C.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hD : D.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image C (H x u) hC
  obtain ⟨j,hj,hmax⟩ := exists_max_image D (H x u) hD
  have he := (f.pair hx hy).fixed p hp
  have ei := (he i).trans (mem_filter.mp hi).2
  have ej := (he j).trans (mem_filter.mp hj).2
  have li := hmin (i+p) (mem_filter.mpr ⟨mem_univ _,ei⟩)
  have hj' := hmax (j+p) (mem_filter.mpr ⟨mem_univ _,ej⟩)
  have hcap := g.cap f (ht ▸ (t*slope x y).val_lt) hu hy (j+p) (i+p)
  have cmp : H x u (i+p) ≤ H x u (j+p) := by
    unfold H at ha ei ej hcap ⊢
    linarith only [ha,ei,ej,hcap]
  by_contra hz
  have l : (0:ℚ) < (p*slope x u).val := by exact_mod_cast (ZMod.val_pos.mpr hz)
  have r : ((p*slope x u).val:ℚ) < n := by exact_mod_cast (p*slope x u).val_lt
  have h := f.pair hx hu
  rcases h.move i p with e|e <;> rcases h.move j p with e'|e' <;>
    linarith only [li,hj',cmp,e,e',l,r,h.osc j i]

structure Period (A : Finset (Load n)) (x y : Load n) (t : ZMod n)
    (m d : ℕ) : Prop where
  X : x ∈ A
  Y : y ∈ A
  size : 2 ≤ m
  pos : 0 < d
  split : n = m*d
  anchor : t*slope x y = (d:ZMod n)
  divides : ∀ u ∈ A, d ∣ (slope x u).val

lemma Family.period (f : Family A K ε z) (hc : 2 ≤ A.card) :
    ∃ x y : Load n, ∃ t : ZMod n, ∃ m d : ℕ,
      Period A x y t m d ∧ (m:ℚ)-1 ≤ 4*m*ε := by
  obtain ⟨x,hx,y,hy,t,hd,g⟩ := f.anchor hc
  let d := (t*slope x y).val
  have ht : (t*slope x y).val = d := rfl
  have hu : d < n := (t*slope x y).val_lt
  have hdn : d ∣ n := g.divides hd hx hy ht (p:=0) (by simp)
  obtain ⟨m,hm⟩ := hdn
  have hmd : n = m*d := hm.trans (mul_comm d m)
  have hm2 : 2 ≤ m := by
    by_contra hh
    have hh' : m ≤ 1 := by omega
    have hv := Nat.mul_le_mul_left d hh'
    omega
  have hb : d ∣ (slope x y).val := g.divides hd hx hy ht (p:=1) (by simp)
  have hp : (m:ZMod n)*slope x y = 0 := by
    rw [← ZMod.natCast_zmod_val (slope x y),← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact hmd.dvd.trans (Nat.mul_dvd_mul_left _ hb)
  refine ⟨x,y,t,m,d,⟨hx,hy,hm2,hd,hmd,(ZMod.natCast_zmod_val _).symm,?_⟩,?_⟩
  · intro u h
    have hfix := g.common f hd hx hy ht (m:ZMod n) hp u h
    rw [← ZMod.natCast_zmod_val (slope x u),← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at hfix
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < m) (hmd.symm.dvd.trans hfix)
  · obtain ⟨a,b,ha,_,_⟩ := g.extremes f hd hx hy ht
    have hw := width (f.fits _ hx) (f.fits _ hy) b a
    rw [ha] at hw
    have hdq : (0:ℚ) < d := by exact_mod_cast hd
    have hnm : (n:ℚ) = (m:ℚ)*d := by exact_mod_cast hmd
    change (n:ℚ) - d ≤ (n:ℚ)*(4*ε) at hw
    rw [hnm] at hw
    apply (mul_le_mul_iff_right₀ hdq).mp
    linarith only [hw]

/-! ## Coordinates on the common subgroup -/

def scale (h : n = m*d) : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨{
    toFun := fun a : ℤ => (a:ZMod n) * (d:ZMod n)
    map_zero' := by simp
    map_add' := by intros; simp [add_mul] },by
    change ((m:ℤ):ZMod n)*(d:ZMod n) = 0
    rw [Int.cast_natCast,← Nat.cast_mul,← h,ZMod.natCast_self]⟩

omit [NeZero n] in
lemma scale_nat (h : n = m*d) (l : ℕ) :
    scale h (l:ZMod m) = (l:ZMod n)*(d:ZMod n) := by
  rw [← Int.cast_natCast l, scale,ZMod.lift_coe]
  simp

variable [NeZero m]

omit [NeZero n] in
lemma scale_apply (h : n = m*d) (a : ZMod m) :
    scale h a = (a.val:ZMod n)*(d:ZMod n) := by
  simpa only [ZMod.natCast_zmod_val] using scale_nat h a.val

omit [NeZero n] in
lemma scale_val (h : n = m*d) (hd : 0 < d) (a : ZMod m) :
    (scale h a).val = a.val*d := by
  rw [scale_apply,← Nat.cast_mul,ZMod.val_natCast_of_lt]
  exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right a.val_lt hd) h.symm

omit [NeZero n] in
lemma scale_inj (h : n = m*d) (hd : 0 < d) : Function.Injective (scale h) := by
  intro a b e
  have q := congrArg ZMod.val e
  rw [scale_val h hd,scale_val h hd] at q
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_right hd q)

omit [NeZero n] in
lemma scale_mul (h : n = m*d) (a b : ZMod m) :
    scale h (a*b) = (b.val:ZMod n)*scale h a := by
  have e := scale_nat h (b.val*a.val)
  rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm b a] at e
  rw [e,scale_apply h a,mul_assoc]

def raw (m d : ℕ) (x u : Load n) : ZMod m :=
  (((slope x u).val / d : ℕ) : ZMod m)

omit [NeZero m] in
lemma Period.raw_scale (b : Period A x y t m d) {u : Load n} (hu : u ∈ A) :
    scale b.split (raw m d x u) = slope x u := by
  rw [raw,scale_nat,← Nat.cast_mul,Nat.div_mul_cancel (b.divides _ hu),ZMod.natCast_zmod_val]

def code (m d : ℕ) (x : Load n) (t : ZMod n) (u : Load n) : ZMod m :=
  raw m d x u * (t.val:ZMod m)

lemma Period.code_scale (b : Period A x y t m d) {u : Load n} (hu : u ∈ A) :
    scale b.split (code m d x t u) = t*slope x u := by
  rw [code,← b.raw_scale hu]
  generalize raw m d x u = a
  have e := scale_nat b.split (a.val*t.val)
  rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val a,ZMod.natCast_zmod_val t] at e
  rw [e,scale_apply b.split a]
  ring

lemma Period.code_one (b : Period A x y t m d) : code m d x t y = 1 := by
  apply scale_inj b.split b.pos
  have he := scale_nat b.split 1
  simp only [Nat.cast_one,one_mul] at he
  rw [b.code_scale b.Y,b.anchor,he]

omit [NeZero m] in
lemma Period.raw_inj (b : Period A x y t m d) (f : Family A K ε z) :
    Set.InjOn (raw m d x) ↑A := by
  intro u hu v hv e
  have ee := congrArg (scale b.split) e
  rw [b.raw_scale hu,b.raw_scale hv,slope,slope] at ee
  exact f.separates hu hv (sub_left_inj.mp ee)

lemma Period.code_inj (b : Period A x y t m d) (f : Family A K ε z) :
    Set.InjOn (code m d x t) ↑A := by
  intro u hu v hv e
  apply b.raw_inj f hu hv
  have hh (l : Load n) : raw m d x y * code m d x t l = raw m d x l := by
    calc
      _ = raw m d x l * code m d x t y := by unfold code; ring
      _ = _ := by rw [b.code_one,mul_one]
  exact (hh u).symm.trans ((congrArg (raw m d x y * ·) e).trans (hh v))

def site (a t : ZMod n) (i : ZMod m) := a + (i.val:ZMod n)*t

lemma Period.grid (b : Period A x y t m d) {u : Load n} (hu : u ∈ A)
    (a : ZMod n) (i j : ZMod m) :
    (site a t i - site a t j) * slope x u =
      scale b.split (code m d x t u * i - code m d x t u * j) := by
  rw [map_sub,scale_mul,scale_mul,b.code_scale hu]
  unfold site
  ring

lemma Period.ramp (b : Period A x y t m d) (f : Family A K ε z) {u : Load n} (hu : u ∈ A)
    (a : ZMod n) :
    ∃ r : ZMod m, ∃ c : ℚ, ∀ i : ZMod m,
      H x u (site a t i) = c + (d:ℚ) * RampFamily.row (code m d x t u) r i := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ
    (fun i : ZMod m => H x u (site a t i)) univ_nonempty
  refine ⟨-(code m d x t u * j),H x u (site a t j),?_⟩
  intro i
  have hh := (f.pair b.X hu).rise (site a t j) (site a t i) (hj i (mem_univ _))
  rw [b.grid hu,scale_val b.split b.pos,Nat.cast_mul] at hh
  rw [RampFamily.row,Int.cast_natCast,← sub_eq_add_neg]
  linarith only [hh]

lemma Period.anchored (b : Period A x y t m d) (f : Family A K ε z)
    (a : ZMod n) (ha : ∀ i, H x y a ≤ H x y i) (u : Load n) (hu : u ∈ A) :
    ∃ r : ZMod m, (code m d x t u = 1 → r = 0) ∧ ∃ c : ℚ, ∀ i : ZMod m,
      H x u (site a t i) = c + (d:ℚ)*RampFamily.row (code m d x t u) r i := by
  by_cases h : code m d x t u = 1
  · have e : u = y := b.code_inj f hu b.Y (h.trans b.code_one.symm)
    subst u
    refine ⟨0,fun _ => rfl,H x y a,fun i => ?_⟩
    have hh := (f.pair b.X b.Y).rise (site a t (0:ZMod m)) (site a t i)
      (by simpa [site] using ha (site a t i))
    rw [b.grid b.Y,scale_val b.split b.pos,Nat.cast_mul,mul_zero,sub_zero] at hh
    simp only [site,ZMod.val_zero,Nat.cast_zero,zero_mul,add_zero] at hh
    simp only [RampFamily.row,add_zero,Int.cast_natCast,site]
    linarith only [hh]
  obtain ⟨r,hc⟩ := b.ramp f hu a
  exact ⟨r,fun e => False.elim (h e),hc⟩

lemma Period.upper (b : Period A x y t m d) (f : Family A K ε z) :
    A.card ≤ RampFamily.ceiling m := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ (H x y) univ_nonempty
  let B := A.image (code m d x t)
  have h0 : (0:ZMod m) ∈ B := mem_image.mpr ⟨x,b.X,by simp [code,raw,slope]⟩
  have h1 : (1:ZMod m) ∈ B := mem_image.mpr ⟨y,b.Y,b.code_one⟩
  have all (l : ZMod m) : ∃ r : ZMod m, (l = 1 → r = 0) ∧
      (l ∈ B → ∃ u ∈ A, ∃ c : ℚ, ∀ i : ZMod m,
        H x u (site a t i) = c+(d:ℚ)*RampFamily.row l r i) := by
    by_cases h : l ∈ B
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨r,hr,hc⟩ := b.anchored f a (fun i => ha i (mem_univ _)) u hu
      exact ⟨r,hr,fun _ => ⟨u,hu,hc⟩⟩
    exact ⟨0,fun _ => rfl,fun hh => False.elim (h hh)⟩
  choose r hr hc using all
  have hpack : RampFamily.Packed B r := by
    intro l hl k hk i j
    obtain ⟨u,hu,c,hc'⟩ := hc l hl
    obtain ⟨v,hv,e,he'⟩ := hc k hk
    have hh := (f.pair hv hu).osc (site a t i) (site a t j)
    have sd (q : ZMod m) : H v u (site a t q) =
        H x u (site a t q)-H x v (site a t q) := by unfold H; ring
    rw [sd,sd,hc',hc',he',he'] at hh
    have hnm : (n:ℚ) = (m:ℚ)*d := by exact_mod_cast b.split
    have hdq : (0:ℚ) < d := by exact_mod_cast b.pos
    suffices (RampFamily.row l (r l) i : ℚ) - RampFamily.row k (r k) i -
        (RampFamily.row l (r l) j - RampFamily.row k (r k) j) < m by exact_mod_cast this
    apply (mul_lt_mul_iff_right₀ hdq).mp
    linarith only [hh,hnm]
  have h := (RampFamily.solution m b.size B r h0 h1 (hr 1 rfl) hpack).1
  rwa [show B.card = A.card from card_image_of_injOn (b.code_inj f)] at h

/-! ## Integer mass makes different labels expensive -/

/-- A negative jump of a sufficiently small positive slope cannot be
preceded by another. Its site must contain a unit of the reference load. -/
lemma Narrow.charge (h : Narrow x y) (hr : 2*(slope x y).val ≤ n) (i : ZMod n) :
    ((slope x y).val:ℚ) ≤ H x y (i+1) - H x y i + (n:ℚ)*x i := by
  have h₁ := h.move i 1
  simp only [one_mul] at h₁
  rcases h₁ with e|e
  · rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ := h.move (i-1) 1
  simp only [one_mul,sub_add_cancel] at h₂
  have ep : H x y i - H x y (i-1) = ((slope x y).val:ℚ) := by
    rcases h₂ with e'|e'
    · exact e'
    have ha : 2*((slope x y).val:ℚ) ≤ n := by exact_mod_cast hr
    linarith only [e,e',ha,h.osc (i-1) (i+1)]
  have ex := scan_lap h.large x i
  have ey := scan_lap h.large y i
  rw [h.mass] at ex
  unfold OutletScan.lap at ex ey
  have he : (x i:ℚ) - y i = 1 := by
    apply (mul_right_inj' (size_ne n)).mp
    unfold H at e ep
    linear_combination ep - e + (n:ℚ)*ex - (n:ℚ)*ey
  have hx : (1:ℚ) ≤ x i := by linarith [show (0:ℚ) ≤ y i by positivity]
  linarith only [e,mul_le_mul_of_nonneg_left hx (size_pos n).le]

lemma Narrow.cost (h : Narrow x y) (hr : 2*(slope x y).val ≤ n) :
    (slope x y).val ≤ units x := by
  have hh := sum_le_sum (s:=univ) (fun i _ => h.charge hr i)
  rw [sum_const_site,sum_add_distrib,sum_sub_distrib,sum_shift,sub_self,zero_add,← mul_sum,
    ← Nat.cast_sum] at hh
  have hw := (mul_le_mul_iff_right₀ (size_pos n)).mp hh
  exact_mod_cast hw

lemma Family.distance (f : Family A K ε z) (hx : x ∈ A) (hy : y ∈ A) :
    (slope x y).val ≤ K ∨ (slope y x).val ≤ K := by
  by_cases h : 2*(slope x y).val ≤ n
  · exact .inl ((f.pair hx hy).cost h |>.trans (f.mass x hx).le)
  have hr : 2*(slope y x).val ≤ n := by
    rw [show slope y x = -slope x y by simp [slope],ZMod.neg_val]
    split <;> omega
  exact .inr ((f.pair hy hx).cost hr |>.trans (f.mass y hy).le)

lemma Period.distance (b : Period A x y t m d) (f : Family A K ε z)
    {i j : ZMod m} (hi : i ∈ A.image (raw m d x)) (hj : j ∈ A.image (raw m d x)) :
    (i-j).val*d ≤ K ∨ (j-i).val*d ≤ K := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  have hh (p q : Load n) (hp : p ∈ A) (hq : q ∈ A) :
      (raw m d x p - raw m d x q).val*d = (slope q p).val := by
    rw [← scale_val b.split b.pos,map_sub,b.raw_scale hp,b.raw_scale hq]
    simp only [slope,sub_sub_sub_cancel_right]
  rw [hh u v hu hv,hh v u hv hu]
  exact f.distance hv hu

lemma adjacent_two (hm : 4 ≤ m) (B : Finset (ZMod m)) (h0 : 0 ∈ B)
    (h : ∀ i ∈ B, ∀ j ∈ B, (i-j).val ≤ 1 ∨ (j-i).val ≤ 1) : B.card ≤ 2 := by
  have hv (i : ZMod m) (hi : i.val ≤ 1) : i = 0 ∨ i = 1 := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with e|e
    · exact .inl ((ZMod.val_eq_zero _).mp e)
    · exact .inr ((ZMod.val_eq_one (by omega : 1 < m) i).mp e)
  have members (i : ZMod m) (hi : i ∈ B) : i = 0 ∨ i = 1 ∨ i = -1 := by
    have he := h i hi 0 h0
    rw [sub_zero,zero_sub] at he
    rcases he with e|e
    · exact (hv i e).imp_right Or.inl
    rcases hv _ e with e'|e'
    · exact .inl (neg_eq_zero.mp e')
    exact .inr (.inr (neg_eq_iff_eq_neg.mp e'))
  have short (i : ZMod m) (hi : B ⊆ {0,i}) : B.card ≤ 2 :=
    le_trans (card_le_card hi) (le_trans (card_insert_le _ _) (by simp))
  by_cases hp : (1:ZMod m) ∈ B
  · have hn : (-1:ZMod m) ∉ B := by
      intro he
      have hh := h 1 hp (-1) he
      rw [show (1:ZMod m)- -1 = 2 by ring,show (-1:ZMod m)-1 = -2 by ring,
        ZMod.neg_val,ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega : 2 < m)] at hh
      have ht : (2:ZMod m) ≠ 0 := by
        rw [← ZMod.val_ne_zero,ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt (by omega : 2 < m)]
        decide
      rw [ite_eq_right ht] at hh
      omega
    refine short 1 ?_
    intro i hi
    simp only [mem_insert,mem_singleton]
    exact (members i hi).imp_right (fun ht => ht.resolve_right (by rintro rfl; contradiction))
  refine short (-1) ?_
  intro i hi
  simp only [mem_insert,mem_singleton]
  exact (members i hi).imp_right (fun ht => ht.resolve_left (by rintro rfl; contradiction))

lemma seven_three (B : Finset (ZMod 7))
    (h : ∀ i ∈ B, ∀ j ∈ B, (i-j).val ≤ 2 ∨ (j-i).val ≤ 2) : B.card ≤ 3 := by
  let C := B.image (fun j => j+3)
  have eq : C.card = B.card := card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have hd : Disjoint B C := by
    rw [disjoint_left]
    intro i hi hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    have hh := h _ hi _ hj
    rw [add_sub_cancel_left,show j-(j+3) = -3 by abel] at hh
    exact (by decide : ¬ ((3:ZMod 7).val ≤ 2 ∨ (-3:ZMod 7).val ≤ 2)) hh
  have hc := card_le_univ (B ∪ C)
  rw [card_union_of_disjoint hd,eq,ZMod.card] at hc
  omega

lemma Period.budget (b : Period A x y t m d) (f : Family A K ε z)
    (hc : 2 ≤ A.card) : Budget m d K A.card := by
  let B := A.image (raw m d x)
  have h0 : (0:ZMod m) ∈ B := mem_image.mpr ⟨x,b.X,by simp [raw,slope]⟩
  have hb : B.card = A.card := card_image_of_injOn (b.raw_inj f)
  have hl (l : ℕ) (h : K < l*d) (i : ZMod m) (hi : i ∈ B) (j : ZMod m) (hj : j ∈ B) :
      (i-j).val < l ∨ (j-i).val < l := by
    have aux (v : ℕ) (e : v*d ≤ K) : v < l :=
      lt_of_not_ge (fun h' => not_lt_of_ge ((Nat.mul_le_mul_right d h').trans e) h)
    exact (b.distance f hi hj).imp (aux _) (aux _)
  have htop := b.upper f
  refine ⟨htop,?_,?_,?_⟩
  · by_contra! e
    have hh : B ⊆ {0} := by
      intro i hi
      have hw := hl 1 (by simpa) i hi 0 h0
      simpa [Nat.lt_one_iff,ZMod.val_eq_zero] using hw
    have hv := card_le_card hh
    rw [hb,card_singleton] at hv
    omega
  · intro h3 hm
    have hm' : m ≠ 2 := by
      rintro rfl
      simp [RampFamily.ceiling] at htop
      omega
    have hm4 : 4 ≤ m := by have := b.size; omega
    by_contra! hlow
    have hu := adjacent_two hm4 B h0 (fun i hi j hj =>
      (hl 2 hlow i hi j hj).imp Nat.le_of_lt_succ Nat.le_of_lt_succ)
    omega
  · intro h4 hm
    subst m
    by_contra! hlow
    have hu := seven_three B (fun i hi j hj =>
      (hl 3 hlow i hi j hj).imp Nat.le_of_lt_succ Nat.le_of_lt_succ)
    omega

lemma upper (hn : 3 ≤ n) (he : ε < 1/4) (hk : k ≤ (recover K z ε).card) :
    Reach n K ε k := by
  by_cases h : k ≤ 1
  · exact .inl h
  let B := recover K z ε
  have f : Family B K ε z := ⟨hn,he,fun _ hx => ((mem_recover hn he _ _).mp hx).1,
    fun _ hx => ((mem_recover hn he _ _).mp hx).2⟩
  have hc : 2 ≤ B.card := le_trans (by omega : 2 ≤ k) hk
  obtain ⟨x,y,t,m,d,b,hm⟩ := f.period hc
  let : NeZero m := ⟨by have := b.size; omega⟩
  obtain ⟨hu,h1,h2,h3⟩ := b.budget f hc
  exact .inr ⟨m,d,b.size,b.pos,b.split,hm,hk.trans hu,h1,
    fun hh => h2 (hh.trans hk),fun hh => h3 (hh.trans hk)⟩

/-! ## Exact simultaneous witnesses from periodic integer certificates -/

/-- Every column is measured against Z with a doubled height.
Second differences only are needed because the fits allow offsets. -/
def Pattern (m k c : ℕ) [NeZero m] : Prop :=
  ∃ (b : Load m) (F : Fin k → Load m) (U : Fin k → ZMod m → ℤ) (Z : ZMod m → ℤ),
    units b = c ∧ Function.Injective F ∧ (∀ j, units (F j) = c) ∧
    ∀ j i, (2*(m:ℤ))*((F j i:ℤ)-b i) = U j (i+1)+U j (i-1)-2*U j i ∧
      |2*U j i-Z i| ≤ (m:ℤ)-1

private lemma harmonic (v : Vec n) (h : ∀ i, lap v i = 0) : ∃ c, ∀ i, v i = c := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ v univ_nonempty
  have ht (k : ℕ) : v (a+(k:ZMod n)) = v a := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := h (a+k)
      unfold lap at he
      rw [Nat.cast_succ,← add_assoc]
      linarith only [he,ih,ha (a+k+1) (mem_univ _),ha (a+k-1) (mem_univ _)]
  refine ⟨v a,fun i => ?_⟩
  simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using ht (i-a).val

lemma total_range (x : Load n) : units x = ∑ i ∈ range n, x (i:ZMod n) := by
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective n e) ?_ ?_
  · intro i hi
    exact ⟨(i:ZMod n),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro i _
    rw [ZMod.natCast_zmod_val]

lemma repeat_range (x : Load m) (d : ℕ) :
    (∑ i ∈ range (m*d), x (i:ZMod m)) = d * units x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.succ_mul]
    congr 1
    rw [total_range]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]

def extend (p : ZMod n →+* ZMod m) (a : ℕ) (x : Load m) : Load n :=
  fun i => x (p i) + if i = 0 then a else 0

lemma total_extend (p : ZMod n →+* ZMod m) (a : ℕ) (x : Load m) (h : n = m*d) :
    units (extend p a x) = d * units x + a := by
  have hh : (∑ i, x (p i)) = d * units x := by
    rw [show (∑ i, x (p i)) = ∑ i ∈ range n, x (p (i:ZMod n)) from
      total_range (fun j => x (p j))]
    simp only [map_natCast]
    rw [h,repeat_range]
  simp only [units,extend,sum_add_distrib,hh,sum_ite_eq',mem_univ,ite_true]

lemma fit_height (hn : 3 ≤ n) (p : ZMod n →+* ZMod m) (x y : Load n)
    (U Z : ZMod m → ℤ) (hm : units y = units x) (he : (m:ℚ)-1 ≤ 4*m*ε)
    (h : ∀ i, (2*(m:ℤ))*((y i:ℤ)-x i) = U (p i+1)+U (p i-1)-2*U (p i))
    (hz : ∀ i, |2*U i-Z i| ≤ (m:ℤ)-1) :
    Fits y (fun i => scan x i + (Z (p i):ℚ)/(4*m)) ε := by
  let v : Vec n := fun i => scan y i - scan x i - (U (p i):ℚ)/(2*m)
  have hv (i : ZMod n) : lap v i = 0 := by
    have hq : (2*(m:ℚ))*((y i:ℚ)-x i) =
        U (p i+1)+ (U (p i-1):ℚ)-2*U (p i) := by exact_mod_cast h i
    have ex := scan_lap hn x i
    have ey := scan_lap hn y i
    rw [hm] at ey
    simp only [lap,v,map_add,map_sub,map_one] at ex ey ⊢
    field_simp [size_ne m]
    linarith only [hq,congrArg ((2*(m:ℚ))*·) ex,congrArg ((2*(m:ℚ))*·) ey]
  obtain ⟨c,hc⟩ := harmonic v hv
  refine ⟨-c,fun i => ?_⟩
  have hq : |2*(U (p i):ℚ)-Z (p i)| ≤ (m:ℚ)-1 := by exact_mod_cast hz (p i)
  have eq : scan y i + -c - (scan x i + (Z (p i):ℚ)/(4*m)) =
      (2*(U (p i):ℚ)-Z (p i))/(4*m) := by
    rw [← hc i]
    unfold v
    field_simp [size_ne m]
    ring
  have hp : (0:ℚ) < 4*m := mul_pos (by norm_num) (size_pos m)
  rw [eq,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm ε]
  exact hq.trans he

variable {c : ℕ}

lemma Pattern.repeat_fit (pat : Pattern m k c) (hn : 3 ≤ n)
    (h : n = m*d) (hk : d*c ≤ K) (he : ε < 1/4) (hc : (m:ℚ)-1 ≤ 4*m*ε) :
    ∃ z : Vec n, k ≤ (recover K z ε).card := by
  obtain ⟨b,F,U,Z,hb,hi,hf,hh⟩ := pat
  have hmn : m ∣ n := ⟨d,h⟩
  let p := ZMod.castHom hmn (ZMod m)
  let a := K-d*c
  let z : Vec n := fun i => scan (extend p a b) i + (Z (p i):ℚ)/(4*m)
  let T : Fin k → Load n := fun j => extend p a (F j)
  have ht : Function.Injective T := by
    intro i j e
    apply hi
    funext l
    obtain ⟨q,hq⟩ := ZMod.castHom_surjective hmn l
    change p q = l at hq
    have eq := congrFun e q
    simp only [T,extend,hq,add_left_inj] at eq
    exact eq
  refine ⟨z,?_⟩
  have sub : univ.image T ⊆ recover K z ε := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [mem_recover hn he]
    have hm : units (T j) = K := by rw [show T j = _ from rfl,total_extend p a (F j) h,hf]; omega
    refine ⟨hm,fit_height hn p (extend p a b) (T j) (U j) Z ?_ hc ?_ (fun i => (hh j i).2)⟩
    · rw [hm,total_extend _ _ _ h,hb]; omega
    · intro i
      simp only [T,extend,Nat.cast_add,add_sub_add_right_eq_sub]
      exact (hh j (p i)).1
  have hbnd := card_le_card sub
  rwa [card_image_of_injective _ ht,card_univ,Fintype.card_fin] at hbnd

private lemma of_table (F : Fin k → Load m) (U : Fin k → ZMod m → ℤ)
    (Z : ZMod m → ℤ) (a : Fin k) (hc : ∀ j, units (F j) = c)
    (hd : ∀ i j, i ≠ j → ∃ u, F i u ≠ F j u)
    (hh : ∀ j i, (2*(m:ℤ))*((F j i:ℤ)-F a i) = U j (i+1)+U j (i-1)-2*U j i ∧
       |2*U j i-Z i| ≤ (m:ℤ)-1) : Pattern m k c := by
  refine ⟨F a,F,U,Z,hc a,?_,hc,hh⟩
  intro i j e
  by_contra h
  obtain ⟨u,hu⟩ := hd i j h
  exact hu (congrFun e u)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma tab3 : Pattern 3 3 1 := by
  refine of_table
    (fun j i => (![![0,0,1],![1,0,0],![0,1,0]] : Fin 3 → Fin 3 → ℕ) j ⟨i.val,i.val_lt⟩)
    (fun j i => (![![0,0,0],![-2,0,2],![0,-2,2]] : Fin 3 → Fin 3 → ℤ) j ⟨i.val,i.val_lt⟩)
    (fun i => (![-2,-2,2] : Fin 3 → ℤ) ⟨i.val,i.val_lt⟩)
    ⟨0,by decide⟩ ?_ ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma tab5 : Pattern 5 5 2 := by
  refine of_table
    (fun j i => (![![0,0,1,0,1],![1,0,1,0,0],![1,0,0,1,0],![0,1,0,1,0],![0,1,0,0,1]] : Fin 5 → Fin 5 → ℕ) j ⟨i.val,i.val_lt⟩)
    (fun j i => (![![0,0,0,0,0],![-4,-2,0,2,4],![-4,0,4,-2,2],![0,-4,2,-2,4],![-2,-4,4,2,0]] : Fin 5 → Fin 5 → ℤ) j ⟨i.val,i.val_lt⟩)
    (fun i => (![-4,-4,4,0,4] : Fin 5 → ℤ) ⟨i.val,i.val_lt⟩)
    ⟨0,by decide⟩ ?_ ?_ ?_ <;> decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma tab7 : Pattern 7 4 3 := by
  refine of_table
    (fun j i => (![![0,0,1,0,1,0,1],![1,0,1,0,1,0,0],![1,0,0,1,1,0,0],![0,1,0,1,0,1,0]] : Fin 4 → Fin 7 → ℕ) j ⟨i.val,i.val_lt⟩)
    (fun j i => (![![0,0,0,0,0,0,0],![-6,-4,-2,0,2,4,6],![-4,0,4,-6,-2,2,6],![0,-6,2,-4,4,-2,6]] : Fin 4 → Fin 7 → ℤ) j ⟨i.val,i.val_lt⟩)
    (fun i => (![-6,-6,2,-6,2,2,6] : Fin 7 → ℤ) ⟨i.val,i.val_lt⟩)
    ⟨0,by decide⟩ ?_ ?_ ?_ <;> decide +kernel

/- Moving one atom from a-1 to a creates a single centered ramp. -/

def atom (a : ZMod m) : Load m := fun i => if i = a then 1 else 0
def bar (a i : ZMod m) : ℤ := 2*((i-a).val:ℤ) + 1 - m

lemma atom_total (a : ZMod m) : units (atom a) = 1 := by
  simp [atom,units]

lemma bar_small (a i : ZMod m) : |bar a i| ≤ (m:ℤ)-1 := by
  have := (i-a).val_lt
  unfold bar
  rw [abs_le]
  omega

lemma bar_step (hm : 2 ≤ m) (a i : ZMod m) :
    bar a (i+1) - bar a i = 2 - 2*(m:ℤ)*atom (a-1) i := by
  let : Fact (1 < m) := ⟨hm⟩
  have h := (i-a).val_lt
  have h1 := ZMod.val_one m
  unfold bar atom
  rw [show i+1-a = (i-a)+1 by abel]
  split
  next hx =>
    have hv : (i-a).val = m-1 := by
      rw [show i-a = -1 by rw [hx]; abel,ZMod.neg_val,ite_eq_right (one_ne_zero),h1]
    rw [show i-a+1 = 0 by rw [hx]; abel,ZMod.val_zero,Nat.cast_one,mul_one]
    omega
  next hx =>
    have hv : (i-a).val + (1:ZMod m).val < m := by
      by_contra! he
      have hz := ZMod.val_add_of_le (a:=i-a) (b:=1) he
      have e : (i-a+1).val = 0 := by omega
      rw [ZMod.val_eq_zero] at e
      exact hx (by linear_combination e)
    rw [ZMod.val_add_of_lt hv,Nat.cast_zero,mul_zero]
    omega

lemma bar_lap (hm : 2 ≤ m) (a i : ZMod m) :
    (2*(m:ℤ))*((atom a i:ℤ)-atom (a-1) i) =
      bar a (i+1)+bar a (i-1)-2*bar a i := by
  have h := bar_step hm a (i-1)
  have e : atom (a-1) (i-1) = atom a i := by simp [atom]
  rw [sub_add_cancel,e] at h
  linarith only [h,bar_step hm a i]

lemma two_rows (hm : 2 ≤ m) : Pattern m 2 1 := by
  let : Fact (1 < m) := ⟨hm⟩
  let b := atom ((0:ZMod m)-1)
  let y := atom (0:ZMod m)
  have hne : b 0 ≠ y 0 := by simp [b,y,atom]
  refine of_table ![b,y] ![(fun _ => 0),bar 0] (bar 0) 0 ?_ ?_ ?_
  · intro j
    fin_cases j <;> simp [b,y,atom_total]
  · intro i j
    fin_cases i <;> fin_cases j <;> intro h
    · exact False.elim (h rfl)
    · exact ⟨0,hne⟩
    · exact ⟨0,Ne.symm hne⟩
    · exact False.elim (h rfl)
  · intro j i
    have s := bar_small (0:ZMod m) i
    fin_cases j
    · simp [s]
    · exact ⟨bar_lap hm 0 i,by change |2*bar 0 i-bar 0 i| ≤ _; rwa [two_mul,add_sub_cancel_right]⟩

lemma double_bar (hm : 4 ≤ m) (a : ZMod m) (ha : a.val = (m+1)/2) (i : ZMod m) :
    |bar 0 i + bar a i| ≤ (m:ℤ)-1 := by
  have hi := i.val_lt
  unfold bar
  rw [sub_zero,abs_le]
  by_cases he : a.val ≤ i.val
  · rw [ZMod.val_sub he]
    omega
  have h0 : a ≠ 0 := ZMod.val_pos.mp (by omega)
  have he' : i.val+(-a).val < m := by
    rw [ZMod.neg_val,ite_eq_right h0]
    omega
  rw [sub_eq_add_neg i a,ZMod.val_add_of_lt he',ZMod.neg_val,ite_eq_right h0]
  omega

def middle (a b : ℤ) := min 0 (min a b) + max 0 (max a b)

lemma middle_ok (a b w : ℤ) (ha : |a| ≤ w) (hb : |b| ≤ w) (hc : |a+b| ≤ w) :
    |2*0-middle a (a+b)| ≤ w ∧ |2*a-middle a (a+b)| ≤ w ∧
    |2*(a+b)-middle a (a+b)| ≤ w := by
  simp only [middle,abs_le,min_def,max_def] at *
  split_ifs <;> omega

lemma pair_total (a b : ZMod m) : units (atom a + atom b) = 2 := by
  simp only [units,Pi.add_apply,sum_add_distrib]
  change units (atom a) + units (atom b) = 2
  rw [atom_total,atom_total]

lemma three_rows (hm : 4 ≤ m) : Pattern m 3 2 := by
  let : Fact (1 < m) := ⟨by omega⟩
  let a := (((m+1)/2:ℕ):ZMod m)
  have ha : a.val = (m+1)/2 := ZMod.val_natCast_of_lt (by omega)
  have h0 : a ≠ 0 := ZMod.val_pos.mp (by omega)
  have h1 : a-1 ≠ 0 := by
    rw [← ZMod.val_ne_zero,ZMod.val_sub (by rw [ZMod.val_one]; omega),ZMod.val_one]
    omega
  let B := atom ((0:ZMod m)-1) + atom (a-1)
  let X := atom 0 + atom (a-1)
  let Y := atom 0 + atom a
  have hb : B 0 ≠ X 0 := by simp [B,X,atom]
  have hy : B 0 ≠ Y 0 := by simp [B,Y,atom,Ne.symm h1,Ne.symm h0]
  have hx : X a ≠ Y a := by
    have hne : a ≠ a-1 := by
      intro h
      exact (one_ne_zero : (1:ZMod m) ≠ 0) (by linear_combination h)
    simp [X,Y,atom,hne]
  let V : ZMod m → ℤ := fun i => bar 0 i + bar a i
  let Z := fun i => middle (bar 0 i) (V i)
  refine of_table ![B,X,Y] ![(fun _ => 0),bar 0,V] Z 0 ?_ ?_ ?_
  · intro j
    fin_cases j <;> simp [B,X,Y,pair_total]
  · intro i j
    fin_cases i <;> fin_cases j <;> intro h
    · exact False.elim (h rfl)
    · exact ⟨0,hb⟩
    · exact ⟨0,hy⟩
    · exact ⟨0,Ne.symm hb⟩
    · exact False.elim (h rfl)
    · exact ⟨a,hx⟩
    · exact ⟨0,Ne.symm hy⟩
    · exact ⟨a,Ne.symm hx⟩
    · exact False.elim (h rfl)
  · intro j i
    have h2 : 2 ≤ m := by omega
    have hw := middle_ok _ _ _ (bar_small 0 i) (bar_small a i) (double_bar hm a ha i)
    fin_cases j
    · exact ⟨by simp,hw.1⟩
    · refine ⟨?_,hw.2.1⟩
      change (2*(m:ℤ))*((X i:ℤ)-B i) = bar 0 (i+1)+bar 0 (i-1)-2*bar 0 i
      simp only [X,B,Pi.add_apply,Nat.cast_add,add_sub_add_right_eq_sub]
      exact bar_lap h2 0 i
    · refine ⟨?_,hw.2.2⟩
      change (2*(m:ℤ))*((Y i:ℤ)-B i) = V (i+1)+V (i-1)-2*V i
      simp only [Y,B,Pi.add_apply,Nat.cast_add,V]
      linarith only [bar_lap h2 0 i,bar_lap h2 a i]

/-! ## Assembling the exact upper and lower laws -/

lemma lower (hn : 3 ≤ n) (hp : 0 ≤ ε) (he : ε < 1/4) (hr : Reach n K ε k) :
    ∃ z : Vec n, k ≤ (recover K z ε).card := by
  rcases hr with hl|⟨l,q,hl,hq,hs,hw,ht,hd,h3,h4⟩
  · let u : Load n := fun i => if i = 0 then K else 0
    have hx : u ∈ recover K (scan u) ε := by
      rw [mem_recover hn he]
      exact ⟨by simp [units,u],0,fun _ => by simpa⟩
    refine ⟨scan u,hl.trans ?_⟩
    exact card_pos.mpr ⟨u,hx⟩
  let : NeZero l := ⟨by omega⟩
  have lift (j c : ℕ) (pat : Pattern l j c) (hc : q*c ≤ K) (hj : k ≤ j) :
      ∃ z : Vec n, k ≤ (recover K z ε).card := by
    obtain ⟨z,hz⟩ := pat.repeat_fit hn hs hc he hw
    exact ⟨z,hj.trans hz⟩
  by_cases h : k ≤ 2
  · exact lift 2 1 (two_rows hl) (by omega) h
  have hk : 3 ≤ k := by omega
  by_cases e3 : l = 3
  · subst l
    norm_num [RampFamily.ceiling] at ht
    exact lift 3 1 tab3 (by omega) ht
  have ha := h3 hk e3
  by_cases e5 : l = 5
  · subst l
    norm_num [RampFamily.ceiling] at ht
    exact lift 5 2 tab5 (by omega) ht
  by_cases h7 : l = 7 ∧ 4 ≤ k
  · obtain ⟨rfl,h7⟩ := h7
    norm_num [RampFamily.ceiling] at ht
    have hv := h4 h7 rfl
    exact lift 4 3 tab7 (by omega) ht
  unfold RampFamily.ceiling at ht
  split_ifs at ht <;> first | omega | exact lift 3 2 (three_rows (by omega)) (by omega) (by omega)

lemma peak_bound (hn : 3 ≤ n) (he : ε < 1/4) (K : ℕ) (z : Vec n) :
    (recover K z ε).card ≤ peak n := by
  rcases upper hn he (le_refl (recover K z ε).card) with h|⟨l,q,_,_,hs,_,ht,_⟩
  · unfold peak
    split_ifs <;> omega
  apply ht.trans
  have h5 : l = 5 → 5 ∣ n := fun e => ⟨q,by rw [← e]; exact hs⟩
  have h7 : l = 7 → 7 ∣ n := fun e => ⟨q,by rw [← e]; exact hs⟩
  unfold RampFamily.ceiling peak
  split_ifs <;> omega

omit [NeZero n] [NeZero m] in
lemma enough (hn : 3 ≤ n) (hm : m ≤ n) :
    (m:ℚ)-1 ≤ 4*m*radius n := by
  have hp : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh : (m:ℚ) ≤ n := by exact_mod_cast hm
  rw [radius]
  field_simp
  linarith

omit [NeZero n] in
lemma peak_reach (hn : 3 ≤ n) : Reach n n (radius n) (peak n) := by
  right
  unfold peak
  split
  next h =>
    obtain ⟨d,hd⟩ := h
    refine ⟨5,d,by omega,by omega,hd,enough hn (by omega),?_⟩
    norm_num [Budget,RampFamily.ceiling]
    omega
  split
  next h =>
    obtain ⟨d,hd⟩ := h
    refine ⟨7,d,by omega,by omega,hd,enough hn (by omega),?_⟩
    norm_num [Budget,RampFamily.ceiling]
    omega
  refine ⟨n,1,by omega,by omega,(mul_one n).symm,enough hn le_rfl,?_⟩
  unfold Budget RampFamily.ceiling
  split_ifs <;> omega

lemma feasible_joint (hn : 3 ≤ n) (he : ε < 1/4) (K : ℕ) : Joint n K ε := by
  intro A
  constructor
  · rintro ⟨z,hz⟩
    have hall := fun x (hx : x ∈ A) => (mem_recover hn he x K).mp (hz hx)
    have hm := fun x (hx : x ∈ A) => (hall x hx).1
    exact ⟨hm,(joint hn he A hm).mp ⟨z,fun x hx => (hall x hx).2⟩⟩
  · rintro ⟨hm,hh⟩
    obtain ⟨z,hz⟩ := (joint hn he A hm).mpr hh
    exact ⟨z,fun x hx => (mem_recover hn he x K).mpr ⟨hm x hx,hz x hx⟩⟩

lemma peak_attained (hn : 3 ≤ n) :
    0 ≤ radius n ∧ radius n < 1/4 ∧
      ∃ z : Vec n, (recover n z (radius n)).card = peak n := by
  have hp : 0 ≤ radius n := by
    have h : (1:ℚ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  have he : radius n < 1/4 := by
    unfold radius
    field_simp [size_ne n]
    linarith
  obtain ⟨z,hz⟩ := lower hn hp he (peak_reach hn)
  exact ⟨hp,he,z,(peak_bound hn he n z).antisymm hz⟩

theorem solution : OutletListTarget := by
  intro n _ hn
  refine ⟨fun K ε hp he => ⟨feasible_joint hn he K,
    fun k => ⟨?_,lower hn hp he⟩,peak_bound hn he K⟩,peak_attained hn,?_,?_⟩
  · rintro ⟨z,hz⟩
    exact upper hn he hz
  · rintro ⟨K,ε,z,_,he,hz⟩
    have hb := peak_bound hn he K z
    rw [hz,peak] at hb
    split_ifs at hb <;> omega
  · intro h
    obtain ⟨hp,he,z,hz⟩ := peak_attained hn
    refine ⟨n,radius n,z,hp,he,hz.trans ?_⟩
    rcases h with rfl|rfl <;> norm_num [peak]

end OutletList
