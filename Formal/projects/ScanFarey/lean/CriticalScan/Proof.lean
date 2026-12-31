module

public import CriticalScan.Target
public import OutletScan.Proof
import Mathlib.Tactic

@[expose] public section

namespace CriticalScan
open Finset OutletScan

variable {n K : ℕ} [NeZero n] {z : Vec n} {x y b : Load n} {ε : ℚ}
  {i j a p : ZMod n} {S : Finset (ZMod n)}

set_option maxHeartbeats 1000000

/-! ## Residuals and their maxima -/

lemma mem_list (x : Load n) (K : ℕ) (z : Vec n) (ε : ℚ) :
    x ∈ candidates K z ε ↔ units x = K ∧ Fits x z ε := by
  rw [candidates,mem_filter,← fits_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hle (i : ZMod n) : x i ≤ K := by
    rw [← h.1]
    exact single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mem_image.mpr ⟨(fun i => ⟨x i,Nat.lt_succ_of_le (hle i)⟩),mem_univ _,rfl⟩

def res (z : Vec n) (x : Load n) (i : ZMod n) := scan x i - z i

def crest (z : Vec n) (x : Load n) : Finset (ZMod n) :=
  univ.filter fun i => ∀ j, res z x j ≤ res z x i

lemma crest_iff : i ∈ crest z x ↔ ∀ j, res z x j ≤ res z x i := by
  simp [crest]

lemma crest_nonempty (z : Vec n) (x : Load n) : (crest z x).Nonempty := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (res z x) univ_nonempty
  exact ⟨i,crest_iff.mpr (fun j => hi j (mem_univ _))⟩

lemma crest_eq (hi : i ∈ crest z x) (hj : j ∈ crest z x) :
    res z x i = res z x j :=
  le_antisymm (crest_iff.mp hj i) (crest_iff.mp hi j)

lemma crest_lt (hi : i ∈ crest z x) (hj : j ∉ crest z x) :
    res z x j < res z x i := by
  have ht := crest_iff.mp hi
  exact lt_of_le_of_ne (ht j) (fun h => hj (crest_iff.mpr fun k => (ht k).trans_eq h.symm))

lemma mass (hx : x ∈ candidates K z ε) : units x = K :=
  ((mem_list _ _ _ _).mp hx).1

lemma bound (hx : x ∈ candidates K z ε) (i j : ZMod n) :
    res z x i - res z x j ≤ 2*ε :=
  (fits_iff x z ε).mp ((mem_list _ _ _ _).mp hx).2 i j

/-- The residue of each increment fixes a discrete slope. -/
def Change (v : Vec n) (a : ZMod n) : Prop :=
  ∀ i j, ∃ r : ℤ, (n:ℚ) * (v i - v j) = r ∧ (r : ZMod n) = (i-j)*a

lemma scan_change (hn : 3 ≤ n) (hm : units x = units y) :
    Change (fun i => scan x i - scan y i) (label x - label y) := by
  intro i j
  suffices hh : ∀ l : ℕ, ∃ r : ℤ,
      (n:ℚ) * ((scan x (j+l)-scan y (j+l)) - (scan x j - scan y j)) = r ∧
      (r : ZMod n) = (l:ZMod n)*(label x - label y) by
    simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using hh (i-j).val
  intro l
  induction l with
  | zero => exact ⟨0,by simp⟩
  | succ l ih =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨t,ht⟩ := step_base hn x (j+l)
    obtain ⟨u,hu⟩ := step_base hn y (j+l)
    rw [hm,base] at ht
    rw [base] at hu
    refine ⟨r+(label x).val-(label y).val+(n:ℤ)*(t-u),?_,?_⟩
    · simp only [Nat.cast_succ,← add_assoc,Int.cast_add,Int.cast_sub,
        Int.cast_natCast,Int.cast_mul]
      field_simp [size_ne n] at ht hu
      linarith
    · push_cast
      simp only [ZMod.natCast_zmod_val,ZMod.natCast_self,er]
      ring

lemma diff (hn : 3 ≤ n) (hm : units x = units y) (z : Vec n) (i j : ZMod n) :
    ∃ r : ℤ,
      (n:ℚ)*((res z x i-res z x j) - (res z y i-res z y j)) = r ∧
      (r : ZMod n) = (i-j)*(label x - label y) := by
  obtain ⟨r,hr,he⟩ := scan_change hn hm i j
  exact ⟨r,by unfold res; linarith only [hr],he⟩

lemma div_int {r : ℤ} {v : ℚ} (h : (n:ℚ)*v = r) (he : (r:ZMod n) = 0) :
    ∃ u : ℤ, v = u := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r n).mp he
  refine ⟨u,?_⟩
  apply mul_left_cancel₀ (size_ne n)
  rw [h,hu,Int.cast_mul,Int.cast_natCast]

lemma same_label (hn : 3 ≤ n) (hm : units x = units y) (hl : label x = label y)
    (z : Vec n) (i j : ZMod n) :
    ∃ u : ℤ, (res z x i-res z x j) - (res z y i-res z y j) = u := by
  obtain ⟨r,hr,er⟩ := diff hn hm z i j
  exact div_int hr (by rw [er,hl,sub_self,mul_zero])

lemma eq_of_constant (hn : 3 ≤ n) (hm : units x = units y) (p : ZMod n)
    (he : ∀ i, res z x i - res z x p = res z y i - res z y p) : x = y := by
  funext i
  have g := scan_lap hn x i
  have h := scan_lap hn y i
  rw [hm] at g
  unfold res at he
  unfold lap at g h
  exact_mod_cast (show (x i:ℚ) = y i by linarith only [he i,he (i+1),he (i-1),g,h])

lemma int_eq {x y : ℚ} (h : ∃ r : ℤ, x-y=r) (h₁ : x-y < 1) (h₂ : y-x < 1) :
    x = y := by
  obtain ⟨r,hr⟩ := h
  have hlo : (-1:ℤ) < r := by exact_mod_cast (show (-1:ℚ) < r by linarith)
  have hhi : r < 1 := by exact_mod_cast (show (r:ℚ) < 1 by linarith)
  rw [show r = 0 by omega,Int.cast_zero] at hr
  exact sub_eq_zero.mp hr

lemma strict_inj (hn : 3 ≤ n) (he : ε < 1/2)
    (hx : x ∈ candidates K z ε) (hy : y ∈ candidates K z ε)
    (hl : label x = label y) (hp : p ∈ crest z x) (hq : p ∈ crest z y) : x = y := by
  have hm := (mass hx).trans (mass hy).symm
  apply eq_of_constant (z:=z) hn hm p
  intro i
  apply int_eq (same_label hn hm hl z i p)
  · linarith only [crest_iff.mp hp i,bound hy p i,he]
  · linarith only [crest_iff.mp hq i,bound hx p i,he]

noncomputable def pick (z : Vec n) (x : Load n) : ZMod n :=
  Classical.choose (crest_nonempty z x)

lemma pick_mem (z : Vec n) (x : Load n) : pick z x ∈ crest z x :=
  Classical.choose_spec (crest_nonempty z x)

def strictKey (f : Load n → ZMod n) (x : Load n) := (label x,f x)

lemma strict_key_inj (hn : 3 ≤ n) (he : ε < 1/2) (K : ℕ) (z : Vec n) :
    Set.InjOn (strictKey (pick z)) ↑(candidates K z ε) := by
  intro x hx y hy heq
  obtain ⟨hl,hp⟩ := Prod.mk.inj heq
  exact strict_inj hn he hx hy hl (pick_mem z x) (hp.symm ▸ pick_mem z y)

lemma strict_bound (hn : 3 ≤ n) (he : ε < 1/2) (K : ℕ) (z : Vec n) :
    (candidates K z ε).card ≤ n^2 := by
  rw [← card_image_of_injOn (strict_key_inj hn he K z)]
  simpa [Fintype.card_prod,ZMod.card,pow_two] using
    (card_le_univ ((candidates K z ε).image (strictKey (pick z))))

/-! ## Counting a slope and a nonempty subset of one of its fibers -/

def values (a : ZMod n) := univ.image (fun i : ZMod n => i*a)
def fiber (a t : ZMod n) := univ.filter (fun i : ZMod n => i*a = t)
def subsets (a t : ZMod n) := (fiber a t).powerset.erase ∅
def tops (a : ZMod n) := (values a).biUnion (subsets a)
abbrev Key (n : ℕ) := ZMod n × Finset (ZMod n)
def domain (n : ℕ) [NeZero n] : Finset (Key n) :=
  univ.biUnion fun a : ZMod n => ({a} : Finset (ZMod n)) ×ˢ tops a

lemma mem_fiber {t : ZMod n} : i ∈ fiber a t ↔ i*a=t := by simp [fiber]

lemma mem_subsets {t : ZMod n} :
    S ∈ subsets a t ↔ S.Nonempty ∧ ∀ i ∈ S, i*a=t := by
  simp only [subsets,mem_erase,mem_powerset,nonempty_iff_ne_empty]
  exact and_congr_right fun _ => by simp [Finset.subset_iff,mem_fiber]

lemma mem_domain :
    (a,S) ∈ domain n ↔ S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i*a = j*a := by
  simp only [domain,mem_biUnion,mem_univ,true_and,mem_product,mem_singleton,tops,mem_subsets]
  constructor
  · rintro ⟨_,rfl,t,_,hs,hh⟩
    exact ⟨hs,fun i hi j hj => (hh i hi).trans (hh j hj).symm⟩
  · rintro ⟨⟨p,hp⟩,hh⟩
    exact ⟨a,rfl,p*a,mem_image.mpr ⟨p,mem_univ _,rfl⟩,⟨p,hp⟩,fun i hi => hh i hi p hp⟩

lemma zero_key (h : S.Nonempty) : (0,S) ∈ domain n :=
  mem_domain.mpr ⟨h,fun i hi j hj => by simp⟩

lemma value_count (a : ZMod n) : (values a).card = n / Nat.gcd n a.val := by
  have he : values a = (range (addOrderOf a)).image (fun k : ℕ => k • a) := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      let m := addOrderOf a
      have hg : (i.val % m) • a = i*a := by
        have h := congrArg (fun k : ℕ => k • a) (Nat.mod_add_div i.val m)
        rw [add_smul,mul_comm m,mul_smul,show m • a = 0 from addOrderOf_nsmul_eq_zero a,
          smul_zero,add_zero,nsmul_eq_mul i.val a,ZMod.natCast_zmod_val] at h
        exact h
      exact mem_image.mpr ⟨i.val%m,mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos a)),hg⟩
    · intro ht
      obtain ⟨k,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨(k:ZMod n),mem_univ _,(nsmul_eq_mul k a).symm⟩
  have hg : Set.InjOn (fun k : ℕ => k • a) ↑(range (addOrderOf a)) := by
    intro i hi j hj hij
    exact nsmul_injOn_Iio_addOrderOf (mem_range.mp hi) (mem_range.mp hj) hij
  rw [he,card_image_of_injOn hg,card_range]
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe a.val (NeZero.ne n)

lemma fiber_count (a : ZMod n) {t : ZMod n} (ht : t ∈ values a) :
    (fiber a t).card = Nat.gcd n a.val := by
  have same (s : ZMod n) (hs : s ∈ values a) : (fiber a s).card = (fiber a t).card := by
    obtain ⟨x,_,e⟩ := mem_image.mp hs
    obtain ⟨y,_,f⟩ := mem_image.mp ht
    refine card_bij (fun i _ => i - x + y) ?_ ?_ ?_
    · intro i hi
      rw [mem_fiber,add_mul,sub_mul,mem_fiber.mp hi,e,f,sub_self,zero_add]
    · intro i _ j _ h
      exact sub_left_inj.mp (add_right_cancel h)
    · intro i hi
      refine ⟨i-y+x,mem_fiber.mpr ?_,by abel⟩
      rw [add_mul,sub_mul,mem_fiber.mp hi,e,f,sub_self,zero_add]
  have hm : Set.MapsTo (fun i : ZMod n => i*a) ↑(univ : Finset (ZMod n)) ↑(values a) :=
    fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have he := card_eq_sum_card_fiberwise hm
  change (univ : Finset (ZMod n)).card = ∑ t ∈ values a, (fiber a t).card at he
  rw [card_univ,ZMod.card,sum_const_nat same] at he
  apply Nat.mul_left_cancel (card_pos.mpr ⟨t,ht⟩ : 0 < (values a).card)
  rw [← he,value_count,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

lemma top_count (a : ZMod n) :
    (tops a).card = n / Nat.gcd n a.val * (2 ^ Nat.gcd n a.val - 1) := by
  have hd : (↑(values a) : Set (ZMod n)).PairwiseDisjoint (subsets a) := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro S hi hj
    obtain ⟨⟨p,hp⟩,he⟩ := mem_subsets.mp hi
    exact hij ((he p hp).symm.trans ((mem_subsets.mp hj).2 p hp))
  have hg (t : ZMod n) (ht : t ∈ values a) :
      (subsets a t).card = 2 ^ Nat.gcd n a.val - 1 := by
    rw [subsets,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,
      fiber_count a ht]
  rw [tops,card_biUnion hd,sum_const_nat hg,value_count]

lemma domain_count (n : ℕ) [NeZero n] : (domain n).card = ceiling n := by
  have hd : (↑(univ : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint
      (fun a => ({a} : Finset (ZMod n)) ×ˢ tops a) := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro s hi hj
    exact hij ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1))
  rw [domain,card_biUnion hd,ceiling]
  apply sum_congr rfl
  intro a _
  rw [card_product,card_singleton,one_mul,top_count]

/-! ## Recovering a nonnegative load from a potential increment -/

lemma harmonic (v : Vec n) (h : ∀ i, lap v i = 0) : ∃ c, ∀ i, v i = c := by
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

lemma sum_lap (v : Vec n) : (∑ i, lap v i) = 0 := by
  simp only [lap,sum_sub_distrib,sum_shift,sum_sub_site,← mul_sum]
  ring

variable {v : Vec n}

lemma Change.integral (hc : Change v a) (i : ZMod n) : ∃ k : ℤ, lap v i = k := by
  obtain ⟨r,hr,er⟩ := hc i (i+1)
  obtain ⟨s,hs,es⟩ := hc i (i-1)
  apply div_int (n:=n) (r:=r+s)
  · rw [Int.cast_add,lap]; linarith
  · rw [Int.cast_add,er,es]; ring

omit [NeZero n] in
lemma Change.unique (hc : Change v a) {u : Vec n} {d : ZMod n}
    (hu : Change u d) (h : ∀ i j, v i-v j = u i-u j) : a = d := by
  obtain ⟨r,hr,er⟩ := hc 1 0
  obtain ⟨s,hs,es⟩ := hu 1 0
  rw [h] at hr
  have eq : r = s := by exact_mod_cast hr.symm.trans hs
  rw [eq,es] at er
  simpa using er.symm

lemma realize (hn : 3 ≤ n) (b : Load n) (hc : Change v a)
    (hp : ∀ i, lap v i ≤ b i) :
    ∃ x : Load n, units x = units b ∧ label x-label b = a ∧
      ∃ c : ℚ, ∀ i, scan x i = scan b i + v i + c := by
  choose k hk using hc.integral
  let x : Load n := fun i => ((b i:ℤ)-k i).toNat
  have eq (i : ZMod n) : (x i:ℚ) = (b i:ℚ)-lap v i := by
    have hl : k i ≤ (b i:ℤ) := by
      exact_mod_cast (show (k i:ℚ) ≤ b i by rw [← hk]; exact hp i)
    rw [hk]
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hl))
  have hm : units x = units b := by
    have ha := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
    rw [sum_sub_distrib,sum_lap,sub_zero] at ha
    unfold units
    exact_mod_cast ha
  let u : Vec n := fun i => scan x i - scan b i - v i
  have hu (i) : lap u i = 0 := by
    have ex := scan_lap hn x i
    have eb := scan_lap hn b i
    have he := eq i
    rw [hm] at ex
    unfold lap at ex eb he
    unfold lap u
    linarith
  obtain ⟨c,hc'⟩ := harmonic u hu
  unfold u at hc'
  refine ⟨x,hm,?_,c,fun i => by linarith [hc' i]⟩
  exact (scan_change hn hm).unique hc (fun i j => by linarith [hc' i,hc' j])

lemma fitted {b : Load n} (hn : 3 ≤ n) (hb : units b = K)
    (hc : Change v a) (hp : ∀ i, lap v i ≤ b i) (w : Vec n)
    (hz : ∀ i, scan b i + v i - z i = w i)
    (hw : ∀ i j, w i - w j ≤ 2*ε) :
    ∃ x ∈ candidates K z ε, label x - label b = a ∧
      ∀ i j, res z x i - res z x j = w i - w j := by
  obtain ⟨x,hm,hl,c,he⟩ := realize hn b hc hp
  have hr (i j : ZMod n) : res z x i - res z x j = w i - w j := by
    rw [res,res,he i,he j,← hz i,← hz j]
    ring
  exact ⟨x,(mem_list _ _ _ _).mpr ⟨hm.trans hb,(fits_iff _ _ _).mpr
    (fun i j => (hr i j).trans_le (hw i j))⟩,hl,hr⟩

/-! ## An injection, even for observations without an exact center -/

abbrev Offset (n : ℕ) := Finset (ZMod n) → ZMod n
def key (z : Vec n) (β : Offset n) (x : Load n) : Key n :=
  (label x - β (crest z x),crest z x)
def codes (K : ℕ) (z : Vec n) (β : Offset n) :=
  (candidates K z (1/2)).image (key z β)
def missing (K : ℕ) (z : Vec n) (β : Offset n) := domain n \ codes K z β

variable {β : Offset n}

lemma closed_inj (hn : 3 ≤ n) (K : ℕ) (z : Vec n) (β : Offset n) :
    Set.InjOn (key z β) ↑(candidates K z (1/2)) := by
  intro x hx y hy e
  obtain ⟨el,et⟩ := Prod.mk.inj e
  change crest z x = crest z y at et
  change label x - β (crest z x) = label y - β (crest z y) at el
  rw [et] at el
  have hl := sub_left_inj.mp el
  have hm := (mass hx).trans (mass hy).symm
  obtain ⟨p,hp⟩ := crest_nonempty z x
  have hq : p ∈ crest z y := et ▸ hp
  apply eq_of_constant (z:=z) hn hm p
  intro i
  by_cases h : i ∈ crest z x
  · rw [crest_eq h hp,crest_eq (show i ∈ crest z y from et ▸ h) hq,sub_self,sub_self]
  have h' : i ∉ crest z y := et ▸ h
  apply int_eq (same_label hn hm hl z i p)
  · linarith only [crest_lt hp h,bound hy p i]
  · linarith only [crest_lt hq h',bound hx p i]

lemma common (hn : 3 ≤ n) (hm : units x = units y)
    (hi : i ∈ crest z x) (hj : j ∈ crest z x)
    (hi' : i ∈ crest z y) (hj' : j ∈ crest z y) :
    i*(label x-label y) = j*(label x-label y) := by
  obtain ⟨r,hr,er⟩ := diff hn hm z i j
  rw [crest_eq hi hj,crest_eq hi' hj',sub_self,sub_self,sub_self,mul_zero] at hr
  have hr0 : r = 0 := by exact_mod_cast hr.symm
  rw [hr0,Int.cast_zero,sub_mul] at er
  exact sub_eq_zero.mp er.symm

lemma good_offset (hn : 3 ≤ n) (K : ℕ) (z : Vec n) :
    ∃ β : Offset n, codes K z β ⊆ domain n := by
  classical
  have ex (s : Finset (ZMod n)) : ∃ a : ZMod n,
      ∀ x ∈ candidates K z (1/2), crest z x = s →
        ∀ i ∈ s, ∀ j ∈ s, i*(label x-a) = j*(label x-a) := by
    by_cases h : ∃ y ∈ candidates K z (1/2), crest z y = s
    · obtain ⟨y,hy,rfl⟩ := h
      refine ⟨label y,fun x hx ht i hi j hj => ?_⟩
      exact common hn ((mass hx).trans (mass hy).symm) (ht.symm ▸ hi) (ht.symm ▸ hj) hi hj
    exact ⟨0,fun x hx ht => False.elim (h ⟨x,hx,ht⟩)⟩
  choose β hβ using ex
  refine ⟨β,?_⟩
  intro k hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  exact mem_domain.mpr ⟨crest_nonempty z x,hβ _ x hx rfl⟩

lemma Center.top (hb : Center K z b) (i : ZMod n) : i ∈ crest z b := by
  obtain ⟨c,hc⟩ := hb.2
  exact crest_iff.mpr fun j => by rw [res,res,hc,hc]

def ref (b : Load n) : Offset n := fun _ => label b

lemma Center.good (hb : Center K z b) (hn : 3 ≤ n) :
    codes K z (ref b) ⊆ domain n := by
  intro k hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  exact mem_domain.mpr ⟨crest_nonempty z x,fun i hi j hj =>
    common hn ((mass hx).trans hb.1.symm) hi hj (hb.top i) (hb.top j)⟩

lemma accounting (hn : 3 ≤ n) (hb : codes K z β ⊆ domain n) :
    (candidates K z (1/2)).card + (missing K z β).card = ceiling n := by
  rw [← domain_count,add_comm,← card_image_of_injOn (closed_inj hn K z β)]
  exact card_sdiff_add_card_eq_card hb

lemma seen {a : ZMod n} {S : Finset (ZMod n)} :
    (a,S) ∈ codes K z (ref b) ↔
      ∃ x ∈ candidates K z (1/2), label x-label b = a ∧ crest z x = S := by
  simp only [codes,key,ref,mem_image,Prod.mk.injEq]

/-! ## Which codes can fail at an exact center? -/

def isolated (p : ZMod n) (S : Finset (ZMod n)) : Prop :=
  p ∈ S ∧ p+1 ∉ S ∧ p-1 ∉ S

lemma row_exists (h : (a,S) ∈ domain n) :
    ∃ v : Vec n, Change v a ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∀ i, v i = 1 ↔ i ∈ S) := by
  obtain ⟨⟨p,hp⟩,hs⟩ := mem_domain.mp h
  let U := fun i : ZMod n => if i ∈ S then n else ((i-p)*a).val
  let v : Vec n := fun i => (U i : ℚ)/n
  have eu (i : ZMod n) : (U i : ZMod n) = (i-p)*a := by
    by_cases hi : i ∈ S
    · simp [U,hi,sub_mul,hs i hi p hp]
    · simp [U,hi]
  refine ⟨v,?_,?_,?_⟩
  · intro i j
    refine ⟨(U i:ℤ)-U j,?_,?_⟩
    · unfold v
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      field_simp [size_ne n]
    · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,eu,eu]
      ring
  · intro i
    have hi : U i ≤ n := by unfold U; split; exact le_rfl; exact ((i-p)*a).val_lt.le
    exact ⟨div_nonneg (by positivity) (size_pos n).le,
      (div_le_one (size_pos n)).mpr (by exact_mod_cast hi)⟩
  · intro i
    rw [show v i = (U i:ℚ)/n from rfl,div_eq_iff (size_ne n),one_mul]
    by_cases hi : i ∈ S
    · simp [U,hi]
    have hu : U i < n := by rw [show U i = _ from ite_eq_right hi]; exact ZMod.val_lt _
    exact iff_of_false (ne_of_lt (by exact_mod_cast hu)) hi

lemma price (hc : Change v a) (hw : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (ht : ∀ i, v i = 1 ↔ i ∈ S) (i : ZMod n) :
    lap v i ≤ 2 ∧ (1 < lap v i → a=0 ∧ isolated i S) := by
  have h₁ := (hw i).2
  have h₂ := (hw (i+1)).1
  have h₃ := (hw (i-1)).1
  have h₀ : lap v i ≤ 2 := by unfold lap; linarith
  refine ⟨h₀,fun h => ?_⟩
  obtain ⟨k,hk⟩ := hc.integral i
  have hk' : 1 < k := by exact_mod_cast (show (1:ℚ)<k by linarith)
  have h₄ : 2 ≤ (k:ℚ) := by exact_mod_cast hk'
  rw [← hk] at h₄
  unfold lap at h₄
  have e : v i = 1 := by linarith
  have f : v (i+1) = 0 := by linarith
  have g : v (i-1) = 0 := by linarith
  obtain ⟨r,hr,er⟩ := hc (i+1) i
  have hr' : r = -(n:ℤ) := by
    exact_mod_cast (show (r:ℚ) = -(n:ℚ) by rw [f,e] at hr; linarith only [hr])
  rw [hr',Int.cast_neg,Int.cast_natCast,ZMod.natCast_self,neg_zero,
    add_sub_cancel_left,one_mul] at er
  exact ⟨er.symm,(ht _).mp e,fun h => by linarith [(ht _).mpr h],
    fun h => by linarith [(ht _).mpr h]⟩

lemma Center.allowed (hb : Center K z b) (hn : 3 ≤ n)
    (h : (a,S) ∈ domain n) (hmin : ∀ i, 1 ≤ b i)
    (htwo : ∀ i, a = 0 → isolated i S → 2 ≤ b i) :
    (a,S) ∈ codes K z (ref b) := by
  obtain ⟨v,hc,hw,ht⟩ := row_exists h
  have hp (i) : lap v i ≤ b i := by
    obtain ⟨hup,hbad⟩ := price hc hw ht i
    rcases le_or_gt (lap v i) 1 with h₁|h₁
    · exact h₁.trans (by exact_mod_cast hmin i)
    obtain ⟨ha,hi⟩ := hbad h₁
    exact hup.trans (by exact_mod_cast htwo i ha hi)
  obtain ⟨c,hz⟩ := hb.2
  obtain ⟨x,hx,hl,he⟩ := fitted (z:=z) (ε:=1/2) hn hb.1 hc hp (fun i => v i + c)
    (fun i => by linarith only [hz i]) (fun i j => by linarith only [(hw i).2,(hw j).1])
  obtain ⟨p,hp'⟩ := (mem_domain.mp h).1
  refine seen.mpr ⟨x,hx,hl,?_⟩
  ext i
  rw [crest_iff,← ht]
  constructor
  · intro h'
    linarith only [h' p,he p i,(ht p).mpr hp',(hw i).2]
  · intro hi j
    linarith only [he j i,hi,(hw j).2]

lemma Center.zero_row (hb : Center K z b) (hn : 3 ≤ n)
    (h : (0,S) ∈ codes K z (ref b)) (i : ZMod n) :
    lap (fun j => if j ∈ S then (1:ℚ) else 0) i ≤ b i := by
  obtain ⟨x,hx,hl,rfl⟩ := seen.mp h
  obtain ⟨p,hp⟩ := crest_nonempty z x
  have hm := (mass hx).trans hb.1.symm
  have row (j : ZMod n) :
      (if j ∈ crest z x then (1:ℚ) else 0) =
        res z x j - res z x p + 1 := by
    by_cases hj : j ∈ crest z x
    · rw [ite_eq_left hj,crest_eq hj hp]; ring
    rw [ite_eq_right hj]
    obtain ⟨r,hr⟩ := same_label hn hm (sub_eq_zero.mp hl) z j p
    rw [crest_eq (hb.top j) (hb.top p),sub_self,sub_zero] at hr
    have hlo : (-1:ℤ) ≤ r := by exact_mod_cast (show (-1:ℚ) ≤ r by linarith [bound hx p j])
    have hhi : r < 0 := by exact_mod_cast (show (r:ℚ) < 0 by linarith [crest_lt hp hj])
    rw [hr,show r = -1 by omega]; norm_num
  have e := scan_lap hn x i
  have f := scan_lap hn b i
  rw [hm] at e
  have eg := crest_eq (hb.top i) (hb.top (i+1))
  have eh := crest_eq (hb.top i) (hb.top (i-1))
  simp only [lap,row,res] at e f eg eh ⊢
  linarith only [e,f,eg,eh,show (0:ℚ) ≤ x i by positivity]

/-! ## A missing triple or an exact center -/

lemma from_triples (hn : 3 ≤ n) (p : ZMod n)
    (h : ∀ j, ∃ x ∈ candidates K z (1/2),
      p ∈ crest z x ∧ p+1 ∈ crest z x ∧ j ∈ crest z x) :
    ∃ b, Center K z b := by
  choose Y hY h₀ h₁ h₂ using h
  let x := Y p
  have hx : x ∈ candidates K z (1/2) := hY p
  have hl (j) : label x = label (Y j) := by
    have e := common hn ((mass hx).trans (mass (hY j)).symm)
      (h₁ p) (h₀ p) (h₁ j) (h₀ j)
    rw [add_mul,one_mul] at e
    exact sub_eq_zero.mp (add_eq_left.mp e)
  let v : Vec n := fun i => res z x p - res z x i
  have hv (i) : ∃ r : ℤ, v i = r := by
    obtain ⟨r,hr⟩ := same_label hn ((mass hx).trans (mass (hY i)).symm) (hl i) z p i
    rw [crest_eq (h₀ i) (h₂ i),sub_self,sub_zero] at hr
    exact ⟨r,hr⟩
  have hc : Change v 0 := by
    intro i j
    obtain ⟨r,hr⟩ := hv i
    obtain ⟨s,hs⟩ := hv j
    refine ⟨(n:ℤ)*(r-s),?_,?_⟩
    · rw [hr,hs,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    · rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,mul_zero]
  have hp (i) : lap v i ≤ x i := by
    have h₃ := crest_iff.mp (h₂ i) (i+1)
    have h₄ := crest_iff.mp (h₂ i) (i-1)
    have e := scan_lap hn (Y i) i
    have f := scan_lap hn x i
    rw [mass (hY i)] at e
    rw [mass hx] at f
    simp only [lap,v,res] at e f h₃ h₄ ⊢
    linarith only [e,f,h₃,h₄,show (0:ℚ) ≤ Y i i by positivity]
  obtain ⟨b,hb,_,c,he⟩ := realize hn x hc hp
  refine ⟨b,hb.trans (mass hx),res z x p + c,fun i => ?_⟩
  rw [he]
  unfold v res
  ring

lemma forbidden (hn : 3 ≤ n) (h : ¬∃ b, Center K z b) (p : ZMod n) :
    ∃ T : Finset (ZMod n), p ∈ T ∧ T.card = 3 ∧
      ∀ x ∈ candidates K z (1/2), ¬ T ⊆ crest z x := by
  have hbad := mt (from_triples (K:=K) (z:=z) hn p) h
  push Not at hbad
  obtain ⟨j,hj⟩ := hbad
  let A : Finset (ZMod n) := {p,p+1,j}
  have hle : A.card ≤ 3 := by
    unfold A
    have hf := card_insert_le p ({p+1,j} : Finset (ZMod n))
    have hg := card_insert_le (p+1) ({j} : Finset (ZMod n))
    rw [card_singleton] at hg
    omega
  obtain ⟨T,hT,_,he⟩ := exists_subsuperset_card_eq (subset_univ A) hle
    (by simpa [ZMod.card] using hn)
  refine ⟨T,hT (by simp [A]),he,fun x hx hs => ?_⟩
  exact hj x hx (hs (hT (by simp [A]))) (hs (hT (by simp [A]))) (hs (hT (by simp [A])))

/-! ## Counting omissions by fixing the membership of three sites -/

def block (T A : Finset (ZMod n)) : Finset (Key n) :=
  (univ \ T).powerset.image fun R => (0,A ∪ R)

variable {T A : Finset (ZMod n)}

lemma block_mem : (a,S) ∈ block T A ↔
    a = 0 ∧ A ⊆ S ∧ ∀ i ∈ T, i ∈ S → i ∈ A := by
  constructor
  · intro h
    obtain ⟨R,hR,e⟩ := mem_image.mp h
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    rw [← e₁,← e₂]
    refine ⟨rfl,subset_union_left,fun i hi h' => ?_⟩
    exact (mem_union.mp h').resolve_right fun hr =>
      (mem_sdiff.mp ((mem_powerset.mp hR) hr)).2 hi
  · rintro ⟨rfl,h₁,h₂⟩
    refine mem_image.mpr ⟨S \ T,mem_powerset.mpr ?_,?_⟩
    · intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
    · apply congrArg (Prod.mk (0:ZMod n))
      ext i
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun e => h₁ e) And.left, fun h =>
        by by_cases ht : i ∈ T; exact .inl (h₂ i ht h); exact .inr ⟨h,ht⟩⟩

lemma block_count (ha : A ⊆ T) (ht : T.card = 3) : (block T A).card = loss n := by
  have hi : Set.InjOn (fun R => ((0:ZMod n),A ∪ R)) ↑(univ \ T).powerset := by
    intro R hr U hu he
    have e := (Prod.mk.inj he).2
    have aux {B : Finset (ZMod n)} (h : B ∈ (univ \ T).powerset) :
        (A ∪ B) \ T = B := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h' => h'.1.resolve_left (fun hi => h'.2 (ha hi)),fun hi =>
        ⟨.inr hi,(mem_sdiff.mp ((mem_powerset.mp h) hi)).2⟩⟩
    exact (aux hr).symm.trans ((congrArg (fun v => v \ T) e).trans (aux hu))
  rw [block,card_image_of_injOn hi,card_powerset,card_sdiff_of_subset (subset_univ T),
    card_univ,ZMod.card,ht,loss]

lemma absent (hn : 3 ≤ n) (h : ¬∃ b, Center K z b) (β : Offset n) :
    loss n ≤ (missing K z β).card ∧
      (4 ≤ n → loss n < (missing K z β).card) := by
  obtain ⟨T,hT,ht,hx⟩ := forbidden hn h 0
  have sub : block T T ⊆ missing K z β := by
    rintro ⟨a,S⟩ hs
    obtain ⟨ha,hS,_⟩ := block_mem.mp hs
    subst a
    refine mem_sdiff.mpr ⟨zero_key ⟨0,hS hT⟩,fun he => ?_⟩
    obtain ⟨x,hx',e⟩ := mem_image.mp he
    have ee : crest z x = S := (Prod.mk.inj e).2
    exact hx x hx' (ee.symm ▸ hS)
  rw [← block_count (Subset.refl T) ht]
  refine ⟨card_le_card sub,fun hn' => ?_⟩
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset (ZMod n)).card by rw [ht,card_univ,ZMod.card]; omega)
  obtain ⟨U,hU,hu,hy⟩ := forbidden hn h p
  have hmem : (0,U) ∈ missing K z β := by
    refine mem_sdiff.mpr ⟨zero_key ⟨p,hU⟩,fun he => ?_⟩
    obtain ⟨y,hy',e⟩ := mem_image.mp he
    have ee : crest z y = U := (Prod.mk.inj e).2
    exact hy y hy' ee.symm.subset
  apply card_lt_card
  refine ⟨sub,fun h' => ?_⟩
  have hs := (block_mem.mp (h' hmem)).2.1
  have heq := eq_of_subset_of_card_le hs (hu.trans ht.symm).le
  exact hp (heq.symm ▸ hU)

/-! ## At an exact center the missing patterns are local -/

def around (p : ZMod n) : Finset (ZMod n) := {p,p+1,p-1}
def holes (p : ZMod n) := block (around p) {p}

omit [NeZero n] in
lemma neighbors (hn : 3 ≤ n) (p : ZMod n) :
    p+1 ≠ p ∧ p-1 ≠ p ∧ p+1 ≠ p-1 := by
  have h₁ : (1:ZMod n) ≠ 0 := by
    let : Fact (1<n) := ⟨by omega⟩
    exact one_ne_zero
  have h₂ : (2:ZMod n) ≠ 0 := by
    have h : ((2:ℕ):ZMod n) ≠ 0 :=
      fun e => (show 2 < n by omega).not_ge
        (Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    exact_mod_cast h
  refine ⟨by simpa using h₁,by simpa using h₁,fun e => h₂ ?_⟩
  linear_combination (norm:=ring) e

lemma holes_count (hn : 3 ≤ n) (p : ZMod n) : (holes p).card = loss n := by
  apply block_count (by simp [around])
  obtain ⟨h₁,h₂,h₃⟩ := neighbors hn p
  simp [around,Ne.symm h₁,Ne.symm h₂,h₃]

lemma holes_mem (hn : 3 ≤ n) :
    (a,S) ∈ holes p ↔ a = 0 ∧ isolated p S := by
  obtain ⟨h₁,h₂,_⟩ := neighbors hn p
  rw [holes,block_mem]
  simp [around,isolated,h₁,h₂]

lemma Center.excluded (hb : Center K z b) (hn : 3 ≤ n) (hp : b p < 2) :
    holes p ⊆ missing K z (ref b) := by
  rintro ⟨a,S⟩ hs
  obtain ⟨rfl,h₀,h₁,h₂⟩ := (holes_mem hn).mp hs
  refine mem_sdiff.mpr ⟨zero_key ⟨p,h₀⟩,fun h => ?_⟩
  have he := hb.zero_row hn h p
  simp only [lap,ite_eq_left h₀,ite_eq_right h₁,ite_eq_right h₂,mul_one,sub_zero] at he
  exact hp.not_ge (by exact_mod_cast he)

lemma full_attained (hn : 3 ≤ n) (h : Full K z) :
    (candidates K z (1/2)).card = ceiling n := by
  obtain ⟨b,hb,hb'⟩ := h
  have hs : domain n ⊆ codes K z (ref b) := by
    rintro ⟨a,S⟩ hf
    exact hb.allowed hn hf (fun i => le_trans (by decide) (hb' i)) (fun i _ _ => hb' i)
  rw [← card_image_of_injOn (closed_inj hn K z (ref b)),← domain_count]
  exact congrArg Finset.card (Subset.antisymm (hb.good hn) hs)

lemma second_attained (hn : 3 ≤ n) (h : Next K z) :
    (candidates K z (1/2)).card + loss n = ceiling n := by
  obtain ⟨b,hb,p,hp,hq⟩ := h
  have hm (i) : 1 ≤ b i := by
    by_cases hi : i=p
    · rw [hi,hp]
    exact (show 1 ≤ 2 by decide).trans (hq i hi)
  have hs : missing K z (ref b) ⊆ holes p := by
    rintro ⟨a,S⟩ ht
    obtain ⟨hd,hc⟩ := mem_sdiff.mp ht
    by_contra h
    apply hc
    apply hb.allowed hn hd hm
    intro i ha hi
    exact hq i (fun e => h ((holes_mem hn).mpr ⟨ha,e ▸ hi⟩))
  have he := accounting hn (hb.good hn)
  rw [Subset.antisymm hs (hb.excluded hn (by omega : b p < 2)),holes_count hn] at he
  exact he

lemma tight_center (hn : 3 ≤ n) (hb : Center K z b) (hp : b p < 2)
    (he : (missing K z (ref b)).card = loss n) : Next K z := by
  have hs := eq_of_subset_of_card_le (hb.excluded hn hp)
    (he.trans (holes_count hn p).symm).le
  have cost : 1 ≤ b p := by
    let S : Finset (ZMod n) := {p,p+1}
    have hit : ((0:ZMod n),S) ∈ codes K z (ref b) := by
      by_contra h
      have hbad := mem_sdiff.mpr ⟨zero_key (show S.Nonempty from ⟨p,by simp [S]⟩),h⟩
      have ht := (holes_mem hn).mp (show (0,S) ∈ holes p by rw [hs]; exact hbad)
      exact ht.2.2.1 (by simp [S])
    have hh := hb.zero_row hn hit p
    obtain ⟨h₁,h₂,h₃⟩ := neighbors hn p
    norm_num [S,lap,h₂,Ne.symm h₃] at hh
    exact_mod_cast hh
  refine ⟨b,hb,p,by omega,fun i hi => ?_⟩
  by_contra! h
  obtain ⟨h₁,h₂,_⟩ := neighbors hn i
  have hh : ((0:ZMod n),{i}) ∈ holes i :=
    (holes_mem hn).mpr ⟨rfl,by simp [isolated,h₁,h₂]⟩
  have ht := hb.excluded hn h hh
  rw [← hs] at ht
  exact hi (mem_singleton.mp ((holes_mem hn).mp ht).2.1).symm

/-! ## The gap theorem and the two extremal centers -/

lemma gap_case (hn : 3 ≤ n) (K : ℕ) (z : Vec n) :
    Full K z ∨
    ((candidates K z (1/2)).card + loss n ≤ ceiling n ∧
      (4 ≤ n → (candidates K z (1/2)).card + loss n = ceiling n → Next K z)) := by
  by_cases h : ∃ b, Center K z b
  · obtain ⟨b,hb⟩ := h
    by_cases h' : ∀ i, 2 ≤ b i
    · exact .inl ⟨b,hb,h'⟩
    push Not at h'
    obtain ⟨p,hp⟩ := h'
    have ha := accounting hn (hb.good hn)
    have hl := card_le_card (hb.excluded hn hp)
    rw [holes_count hn] at hl
    exact .inr ⟨by omega,fun _ he => tight_center hn hb hp (by omega)⟩
  obtain ⟨β,hβ⟩ := good_offset hn K z
  have ha := accounting hn hβ
  obtain ⟨hl,hs⟩ := absent hn h β
  refine .inr ⟨by omega,fun hn' he => ?_⟩
  have := hs hn'
  omega

lemma classification (hn : 3 ≤ n) (K : ℕ) (z : Vec n) :
    (candidates K z (1/2)).card ≤ ceiling n ∧
    ((candidates K z (1/2)).card = ceiling n ↔ Full K z) ∧
    ((candidates K z (1/2)).card ≠ ceiling n →
      (candidates K z (1/2)).card + loss n ≤ ceiling n) ∧
    (4 ≤ n → ((candidates K z (1/2)).card + loss n = ceiling n ↔ Next K z)) := by
  have hpos : 0 < loss n := by unfold loss; positivity
  rcases gap_case hn K z with h | ⟨hl,hh⟩
  · have he := full_attained hn h
    exact ⟨he.le,⟨fun _ => h,fun _ => he⟩,fun h' => False.elim (h' he),
      fun _ => ⟨fun _ => by omega,second_attained hn⟩⟩
  exact ⟨by omega,⟨fun _ => by omega,full_attained hn⟩,fun _ => hl,
    fun hn' => ⟨hh hn',second_attained hn⟩⟩

lemma full_mass (hn : 3 ≤ n) (K : ℕ) :
    (∃ z : Vec n, (candidates K z (1/2)).card = ceiling n) ↔ 2*n ≤ K := by
  constructor
  · rintro ⟨z,he⟩
    obtain ⟨b,hb,h⟩ := (classification hn K z).2.1.mp he
    have hh := sum_le_sum (s:=univ) (fun i _ => h i)
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm] at hh
    exact hh.trans hb.1.le
  · intro hk
    let b : Load n := fun i => 2 + if i = 0 then K-2*n else 0
    have hb : units b = K := by
      simp only [units,b,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
        sum_ite_eq',mem_univ,ite_true]
      omega
    exact ⟨scan b,full_attained hn ⟨b,⟨hb,0,fun _ => sub_self _⟩,fun i => Nat.le_add_right _ _⟩⟩

lemma next_mass (hn : 3 ≤ n) (hk : 2*n ≤ K+1) :
    ∃ z : Vec n, (candidates K z (1/2)).card + loss n = ceiling n := by
  let : Fact (1<n) := ⟨by omega⟩
  let b : Load n := fun i => (if i = 0 then 1 else 2) + if i=1 then K+1-2*n else 0
  have h (i : ZMod n) : b i + (if i=0 then 1 else 0) =
      2 + (if i=1 then K+1-2*n else 0) := by
    unfold b
    split_ifs <;> omega
  have hs := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
    sum_ite_eq',mem_univ,ite_true] at hs
  have hb : units b = K := by unfold units; omega
  refine ⟨scan b,second_attained hn ⟨b,⟨hb,0,fun _ => sub_self _⟩,0,?_,?_⟩⟩
  · simp [b]
  · intro i hi
    simpa only [b,ite_eq_right hi] using
      (Nat.le_add_right 2 (if i=1 then K+1-2*n else 0))

theorem solution : CriticalScanTarget := by
  intro n _ hn K
  exact ⟨fun z ε x => mem_list x K z ε,
    fun z _ _ he => strict_bound hn he K z,classification hn K,full_mass hn K,
    next_mass hn⟩

end CriticalScan
