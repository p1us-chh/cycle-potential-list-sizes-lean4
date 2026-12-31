module

public import ScanPolytrope.Target
public import ScanEntropy.Proof
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

noncomputable section

namespace ScanPolytrope
open Finset OutletScan CriticalScan ScanEntropy
open scoped Classical

set_option maxHeartbeats 1500000

/-! ## A weighted bound for directed relations -/

variable {X : Type} {R : X → X → Prop} {S A : Finset X} {t : ℚ} {q : ℕ}

def Free (R : X → X → Prop) (S : Finset X) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ R i j

def Limited (R : X → X → Prop) (q : ℕ) (S : Finset X) : Prop :=
  ∀ A ⊆ S, Free R A → A.card ≤ q

def deg (R : X → X → Prop) (S : Finset X) (i : X) : ℕ :=
  (S.filter (R i)).card

def weight (R : X → X → Prop) (t : ℚ) (S : Finset X) (i : X) : ℚ :=
  t ^ deg R S i

def value (R : X → X → Prop) (t : ℚ) (S : Finset X) : ℚ :=
  ∑ i ∈ S, weight R t S i

def boundSum (q : ℕ) (t : ℚ) (k : ℕ) :=
  ∑ j ∈ range k, t^(j/q)

def Greedy (R : X → X → Prop) (f : X → ℚ) (S A : Finset X) : Prop :=
  A ⊆ S ∧ Free R A ∧ ∀ x ∈ S, x ∉ A →
    ∃ i ∈ A, (R x i ∨ R i x) ∧ f x ≤ f i

lemma greedy_exists (hi : ∀ i, ¬ R i i) (f : X → ℚ) (S : Finset X) :
    ∃ A, Greedy R f S A := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨∅,by simp [Greedy,Free,h]⟩
    obtain ⟨p,hp,hm⟩ := exists_max_image S f h
    let T := S.filter (fun x => x ≠ p ∧ ¬ R x p ∧ ¬ R p x)
    have ht : T ⊂ S := by
      refine ⟨filter_subset _ _,fun e => ?_⟩
      exact (mem_filter.mp (e hp)).2.1 rfl
    obtain ⟨A,ha,hf,hh⟩ := ih T ht
    have e (x) (hx : x ∈ A) : x ≠ p ∧ ¬ R x p ∧ ¬ R p x :=
      (mem_filter.mp (ha hx)).2
    refine ⟨insert p A,insert_subset hp (ha.trans ht.1),?_,?_⟩
    · intro i hii0 j hj0
      rcases mem_insert.mp hii0 with rfl|hii <;> rcases mem_insert.mp hj0 with rfl|hj
      · exact hi _
      · exact (e _ hj).2.2
      · exact (e _ hii).2.1
      · exact hf i hii j hj
    · intro x hx hn
      have hn' := mt mem_insert.mpr hn
      by_cases he : R x p ∨ R p x
      · exact ⟨p,mem_insert_self _ _,he,hm x hx⟩
      obtain ⟨i,hi',h1,h2⟩ := hh x (mem_filter.mpr
        ⟨hx,fun h => hn' (Or.inl h),fun h => he (Or.inl h),fun h => he (Or.inr h)⟩)
        (fun h => hn' (Or.inr h))
      exact ⟨i,mem_insert_of_mem hi',h1,h2⟩

lemma Greedy.pos {f : X → ℚ} (g : Greedy R f S A) (hs : S.Nonempty) :
    A.Nonempty := by
  obtain ⟨x,hx⟩ := hs
  by_cases ha : x ∈ A
  · exact ⟨x,ha⟩
  obtain ⟨i,hi,_⟩ := g.2.2 x hx ha
  exact ⟨i,hi⟩

lemma decay (ht : 0 ≤ t) (hu : t < 1) (k : ℕ) :
    t^k + k*((1-t)*t^k) ≤ 1 ∧
      (t^k + k*((1-t)*t^k) = 1 → k = 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : t^k ≤ 1 := pow_le_one₀ ht hu.le
    have h := mul_le_mul_of_nonneg_left ih.1 ht
    have h' := mul_le_mul_of_nonneg_left he (show 0 ≤ (1-t)*t by
      exact mul_nonneg (by linarith) ht)
    have es : t^(k+1) + (↑(k+1:ℕ):ℚ)*((1-t)*t^(k+1)) < 1 := by
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [h,h',sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)]
    exact ⟨es.le,fun e => (es.ne e).elim⟩

variable [DecidableEq X]

lemma deg_split (hs : A ⊆ S) (R : X → X → Prop) (i : X) :
    deg R S i = deg R A i + deg R (S \ A) i := by
  unfold deg
  rw [← card_sdiff_add_card_eq_card (filter_subset_filter _ hs),add_comm]
  congr 2
  ext x
  simp only [mem_sdiff,mem_filter]
  tauto

omit [DecidableEq X] in
lemma weight_nonneg (ht : 0 ≤ t) (R : X → X → Prop) (S : Finset X) (i : X) :
    0 ≤ weight R t S i := pow_nonneg ht _

def paid (R : X → X → Prop) (t : ℚ) (S : Finset X) (i : X) :=
  weight R t S i + deg R S i * ((1-t) * weight R t S i)

lemma charge (ht : 0 ≤ t) (hu : t < 1)
    (g : Greedy R (weight R t S) S A) :
    value R t S ≤ (∑ i ∈ A, paid R t S i) + t * value R t (S \ A) := by
  let T := S \ A
  let c (x i : X) : ℚ := if R i x then (1-t) * weight R t S i else 0
  have cp (x i) : 0 ≤ c x i := by
    unfold c
    split
    · exact mul_nonneg (by linarith) (weight_nonneg ht _ _ _)
    · exact le_rfl
  have per (x) (hx : x ∈ T) :
      weight R t S x ≤ (∑ i ∈ A, c x i) + t * weight R t T x := by
    obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,hr,hw⟩ := g.2.2 x hxs hxa
    have splitW : weight R t S x = t^(deg R A x) * weight R t T x := by
      rw [weight,deg_split g.1,pow_add]
      rfl
    rcases hr with h|h
    · have hpos : 1 ≤ deg R A x := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
      have he := pow_le_pow_of_le_one ht hu.le hpos
      rw [pow_one] at he
      rw [splitW]
      exact le_add_of_nonneg_of_le (sum_nonneg (fun i _ => cp x i))
        (mul_le_mul_of_nonneg_right he (weight_nonneg ht _ _ _))
    · have he := single_le_sum (f:=c x) (fun j _ => cp x j) hi
      have ce : c x i = (1-t)*weight R t S i := ite_eq_left h
      rw [ce] at he
      have hst : weight R t S x ≤ weight R t T x := by
        rw [splitW]
        exact mul_le_of_le_one_left (weight_nonneg ht _ _ _) (pow_le_one₀ ht hu.le)
      linarith only [he,mul_le_mul_of_nonneg_left hst ht,
        mul_le_mul_of_nonneg_left hw (show 0 ≤ 1-t by linarith)]
  have col (i : X) :
      (∑ x ∈ T, c x i) ≤ deg R S i * ((1-t)*weight R t S i) := by
    calc
      _ ≤ ∑ x ∈ S, c x i :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => cp x i)
      _ = _ := by
        unfold c deg
        rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ep := sum_le_sum per
  rw [sum_add_distrib,sum_comm,← mul_sum] at ep
  have ec := sum_le_sum (s:=A) (fun i _ => col i)
  have ee := sum_sdiff g.1 (f:=weight R t S)
  unfold value paid
  rw [sum_add_distrib]
  unfold T at ep ec
  linarith only [ep,ec,ee]

lemma step_bound (ht : 0 ≤ t) (hu : t < 1) (hq : 0 < q)
    {a k : ℕ} (ha : a ≤ q) :
    (a:ℚ) + t * boundSum q t k ≤ boundSum q t (a+k) ∧
      ((a:ℚ) + t * boundSum q t k = boundSum q t (a+k) → k = 0 ∨ a = q) := by
  have e0 : (∑ j ∈ range a, t^(j/q)) = a := by
    calc
      _ = ∑ _j ∈ range a, (1:ℚ) := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.div_eq_of_lt ((mem_range.mp hj).trans_le ha),pow_zero]
      _ = _ := by simp
  have es (j : ℕ) (_hj : j ∈ range k) : t*t^(j/q) ≤ t^((a+j)/q) := by
    rw [← pow_succ']
    apply pow_le_pow_of_le_one ht hu.le
    rw [← Nat.add_div_right j hq]
    apply Nat.div_le_div_right
    omega
  unfold boundSum
  rw [sum_range_add,e0,mul_sum]
  refine ⟨add_le_add_right (sum_le_sum es) _,fun h => ?_⟩
  by_cases h0 : k = 0
  · exact Or.inl h0
  right
  by_contra hn
  have he := (sum_eq_sum_iff_of_le es).mp (add_left_cancel h) 0
    (mem_range.mpr (Nat.pos_of_ne_zero h0))
  simp [Nat.div_eq_of_lt (lt_of_le_of_ne ha hn)] at he
  exact hu.ne he

omit [DecidableEq X] in
lemma pay_le (ht : 0 ≤ t) (hu : t < 1) (R : X → X → Prop) (S A : Finset X) :
    (∑ i ∈ A, paid R t S i) ≤ (A.card:ℚ) ∧
      ((∑ i ∈ A, paid R t S i) = A.card → ∀ i ∈ A, deg R S i = 0) := by
  have hp (i) (_hi : i ∈ A) : paid R t S i ≤ 1 := (decay ht hu _).1
  refine ⟨by simpa using sum_le_sum hp,fun he i hi => (decay ht hu _).2 ?_⟩
  exact (sum_eq_sum_iff_of_le hp).mp (by simpa using he) i hi

omit [DecidableEq X] in
lemma weighted (ht : 0 ≤ t) (hu : t < 1) (hq : 0 < q)
    (hi : ∀ i, ¬ R i i) (lim : Limited R q S) :
    value R t S ≤ boundSum q t S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,value,boundSum]
    obtain ⟨A,g⟩ := greedy_exists hi (weight R t S) S
    have hA := g.pos h
    have hs : S \ A ⊂ S := by
      obtain ⟨x,hx⟩ := hA
      exact ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (g.1 hx))).2 hx⟩
    have er := ih _ hs (fun U hU => lim U (hU.trans hs.1))
    have es := (step_bound (k:=(S \ A).card) ht hu hq (lim A g.1 g.2.1)).1
    rw [add_comm A.card,card_sdiff_add_card_eq_card g.1] at es
    exact (charge ht hu g).trans ((add_le_add (pay_le ht hu R S A).1
      (mul_le_mul_of_nonneg_left er ht)).trans es)

lemma extremal_sources (ht : 0 < t) (hu : t < 1) (hq : 0 < q)
    (hi : ∀ i, ¬ R i i) (lim : Limited R q S) (hs : q ≤ S.card)
    (ev : value R t S = boundSum q t S.card) :
    ∃ A ⊆ S, A.card = q ∧
      (∀ a ∈ A, ∀ x ∈ S, ¬ R a x) ∧ ∀ x ∈ S \ A, deg R A x = 1 := by
  obtain ⟨A,g⟩ := greedy_exists hi (weight R t S) S
  let T := S \ A
  have lim' : Limited R q T := fun U hU => lim U (hU.trans sdiff_subset)
  have er := weighted ht.le hu hq hi lim'
  have es := step_bound (k:=T.card) ht.le hu hq (lim A g.1 g.2.1)
  have ea : A.card+T.card=S.card := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card g.1
  rw [ea] at es
  have ec := charge ht.le hu g
  change value R t S ≤ (∑ i ∈ A, paid R t S i) + t * value R t T at ec
  have ep := pay_le ht.le hu R S A
  have eq := es.2 (by linarith only [es.1,ev,ec,ep.1,mul_le_mul_of_nonneg_left er ht.le])
  have eg := ep.2 (by linarith only [es.1,ev,ec,ep.1,mul_le_mul_of_nonneg_left er ht.le])
  have hc : A.card = q := by
    rcases eq with h|h
    · have := lim A g.1 g.2.1
      omega
    · exact h
  have src (a) (ha : a ∈ A) (x) (hx : x ∈ S) : ¬ R a x := by
    intro hr
    have he : 0 < deg R S a := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hr⟩⟩
    exact he.ne' (eg a ha)
  refine ⟨A,g.1,hc,src,?_⟩
  have pos (x) (hx : x ∈ T) : 1 ≤ deg R A x := by
    obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,hr,_⟩ := g.2.2 x hxs hxa
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hr.resolve_right (src a ha x hxs)⟩⟩
  have per (x) (hx : x ∈ T) : weight R t S x ≤ t * weight R t T x := by
    rw [weight,deg_split g.1,pow_add]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_of_le_one ht.le hu.le (pos x hx))
      (weight_nonneg ht.le _ _ _)
  have ee : (∑ x ∈ T, weight R t S x) = ∑ x ∈ T, t * weight R t T x := by
    apply le_antisymm (sum_le_sum per)
    rw [← mul_sum]
    have ep' : (∑ i ∈ A, weight R t S i) = A.card := by
      simp only [weight]
      rw [sum_congr rfl (fun i hi => show t^deg R S i = 1 by rw [eg i hi,pow_zero])]
      simp
    have e := sum_sdiff g.1 (f:=weight R t S)
    change (∑ x ∈ T, weight R t S x) + _ = value R t S at e
    change t * value R t T ≤ _
    linarith only [e,ep',ev,es.1,mul_le_mul_of_nonneg_left er ht.le]
  intro x hx
  have e := (sum_eq_sum_iff_of_le per).mp ee x hx
  rw [weight,deg_split g.1,pow_add] at e
  have he : t^(deg R A x) = t :=
    mul_right_cancel₀ (show t^(deg R T x) ≠ 0 by positivity) e
  have h := pos x hx
  by_contra hh
  have h' := pow_le_pow_of_le_one ht.le hu.le (show 2 ≤ deg R A x by omega)
  nlinarith

variable [Fintype X]

lemma class_map {A : Finset X} (lim : Limited R q univ) (hi : ∀ i, ¬ R i i)
    (hc : A.card = q) (hs : ∀ a ∈ A, ∀ x ∈ (univ : Finset X), ¬ R a x)
    (hd : ∀ x ∈ (univ \ A), deg R A x = 1) :
    ∃ f : X → X, (univ.image f).card=q ∧
      ∀ x y, x ≠ y → ¬ R x y → ¬ R y x → f x ≠ f y := by
  have choose_class (x : X) : ∃ a ∈ A, (x ∈ A → a=x) ∧
      (∀ b ∈ A, R x b → b=a) ∧ (x ∉ A → R x a) := by
    by_cases h : x ∈ A
    · exact ⟨x,h,fun _ => rfl,fun b _ e => (hs x h b (mem_univ _) e).elim,
        fun e => (e h).elim⟩
    obtain ⟨a,ha⟩ := card_eq_one.mp (hd x (mem_sdiff.mpr ⟨mem_univ _,h⟩))
    have e := mem_filter.mp (ha.symm ▸ mem_singleton_self a : a ∈ A.filter (R x))
    refine ⟨a,e.1,fun h' => (h h').elim,fun b hb he => ?_,fun _ => e.2⟩
    exact mem_singleton.mp (ha ▸ (mem_filter.mpr ⟨hb,he⟩ : b ∈ A.filter (R x)))
  choose f hf fix hit out using choose_class
  have eq : univ.image f = A := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr (fun x _ => hf x)
    · exact fun x hx => mem_image.mpr ⟨x,mem_univ _,fix x hx⟩
  refine ⟨f,by rw [eq,hc],?_⟩
  intro x y hxy hr hr' e
  have hx : x ∉ A := by
    intro h
    by_cases h' : y ∈ A
    · exact hxy ((fix x h).symm.trans (e.trans (fix y h')))
    · rw [fix x h] at e
      exact hr' (e.symm ▸ out y h')
  have hy : y ∉ A := by
    intro h
    rw [fix y h] at e
    exact hr (e ▸ out x hx)
  let B := A.erase (f x)
  have bx (b) (hb : b ∈ B) : ¬ R x b :=
    fun h => (mem_erase.mp hb).1 (hit x b (mem_erase.mp hb).2 h)
  have by' (b) (hb : b ∈ B) : ¬ R y b :=
    fun h => (mem_erase.mp hb).1 ((hit y b (mem_erase.mp hb).2 h).trans e.symm)
  have bs (b) (hb : b ∈ B) (v) : ¬ R b v :=
    hs b (mem_erase.mp hb).2 v (mem_univ _)
  have hfree : Free R (insert x (insert y B)) := by
    intro a ha b hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb <;>
      first | exact hi _ | exact hr | exact hr' | exact bx _ hb | exact by' _ hb |
        exact bs _ ha _
  have bound := lim _ (subset_univ _) hfree
  have hbx : x ∉ B := fun h => hx (mem_erase.mp h).2
  have hby : y ∉ B := fun h => hy (mem_erase.mp h).2
  rw [card_insert_of_notMem (by simp [hxy,hbx]),card_insert_of_notMem hby] at bound
  have he : B.card = A.card - 1 := card_erase_of_mem (hf x)
  omega

lemma full_partition (ht : 0 < t) (hu : t < 1) (hq : 0 < q)
    (hi : ∀ i, ¬ R i i) (lim : Limited R q univ) (hs : q ≤ Fintype.card X)
    (ev : value R t univ = boundSum q t (Fintype.card X)) :
    ∃ f : X → X, (univ.image f).card=q ∧
      (∀ x y, x ≠ y → ¬ R x y → ¬ R y x → f x ≠ f y) ∧
      ∀ x y, R x y → f x = f y ∧ ¬ R y x := by
  rw [← card_univ] at hs ev
  obtain ⟨A,_,hc,ha,hd⟩ := extremal_sources ht hu hq hi lim hs ev
  obtain ⟨f,hf,sep⟩ := class_map lim hi hc ha hd
  refine ⟨f,hf,sep,?_⟩
  intro x y hr
  have hxy : x ≠ y := fun e => hi y (e ▸ hr)
  by_contra h
  obtain ⟨P,eP⟩ : ∃ P : X → X → Prop, ∀ a b, P a b ↔ R a b ∧ ¬(a=x ∧ b=y) :=
    ⟨fun a b => R a b ∧ ¬(a=x ∧ b=y),fun _ _ => Iff.rfl⟩
  have lim' : Limited P q univ := by
    intro B _ hb
    have inj : Set.InjOn f (B:Set X) := by
      intro a ha' b hb' e
      by_contra hn
      have hp : ∀ i ∈ B, ∀ j ∈ B, f i = f j → ¬ R i j := by
        intro i h1 j h2 equ r
        obtain ⟨rfl,rfl⟩ := of_not_not (fun en => hb i h1 j h2 ((eP _ _).mpr ⟨r,en⟩))
        exact h ⟨equ,fun rev => hb _ h2 _ h1 ((eP _ _).mpr ⟨rev,fun p => hxy p.1.symm⟩)⟩
      exact sep a b hn (hp a ha' b hb' e) (hp b hb' a ha' e.symm) e
    rw [← card_image_of_injOn inj,← hf]
    exact card_le_card (image_mono f (subset_univ _))
  have ub := weighted ht.le hu hq (show ∀ i, ¬ P i i from fun i e => hi i ((eP _ _).mp e).1) lim'
  have sub (i) : univ.filter (P i) ⊆ univ.filter (R i) :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,((eP _ _).mp (mem_filter.mp h).2).1⟩
  have ss : deg P univ x < deg R univ x := by
    unfold deg
    refine card_lt_card ⟨sub x,?_⟩
    intro he
    exact ((eP _ _).mp (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ _,hr⟩))).2).2 ⟨rfl,rfl⟩
  have st : value R t univ < value P t univ := by
    apply sum_lt_sum
    · exact fun i _ => pow_le_pow_of_le_one ht.le hu.le (card_le_card (sub i))
    · refine ⟨x,mem_univ _,?_⟩
      have e := pow_le_pow_of_le_one ht.le hu.le ss
      rw [pow_succ] at e
      exact lt_of_le_of_lt e (mul_lt_of_lt_one_right (by positivity) hu)
  exact st.not_ge (ub.trans_eq ev.symm)

/-! ## Heights in a projected cube -/

variable {K n m : ℕ} [NeZero K] {α : ℚ} {z : Vec K} {i j : ZMod K}

lemma spacing_exists (K : ℕ) [NeZero K] (hl : 0 ≤ α) (hu : α < 1) :
    ∃ q, Spacing K α q := by
  let D := ⌊1/(1-α)⌋₊
  have hd : 0 < 1-α := sub_pos.mpr hu
  have he : (1:ℚ) ≤ 1/(1-α) := (one_le_div hd).mpr (by linarith)
  have hp : 1 ≤ D := Nat.le_floor
    (by simpa using he)
  refine ⟨min K D,lt_min (NeZero.pos K) hp,min_le_left _ _,?_,?_⟩
  · apply (le_div_iff₀ hd).mp
    exact le_trans (Nat.cast_le.mpr (min_le_right K D)) (Nat.floor_le (by positivity))
  · rcases le_total K D with h|h
    · exact Or.inl (min_eq_left h)
    · right
      rw [min_eq_right h]
      exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)

def frac (z : Vec K) (i : ZMod K) := z i - ⌊z i⌋
def jump (z : Vec K) (i j : ZMod K) : ℤ :=
  if frac z i < frac z j ∨ (frac z i = frac z j ∧ i.val ≤ j.val) then 0 else 1
def top (z : Vec K) (i j : ZMod K) := ⌊z j⌋ - ⌊z i⌋ - jump z i j
def turn (z : Vec K) (i j : ZMod K) := z j-z i-(top z i j:ℚ)
def bad (z : Vec K) (α : ℚ) (i j : ZMod K) := α < turn z i j

omit [NeZero K] in
lemma frac_range (z : Vec K) (i : ZMod K) : 0 ≤ frac z i ∧ frac z i < 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le _),by unfold frac; linarith [Int.lt_floor_add_one (z i)]⟩

omit [NeZero K] in
lemma turn_eq (z : Vec K) (i j : ZMod K) :
    turn z i j = frac z j-frac z i+jump z i j := by
  unfold turn top frac
  push_cast
  ring

omit [NeZero K] in
lemma turns (z : Vec K) (i j : ZMod K) :
    0 ≤ turn z i j ∧ turn z i j ≤ 1 ∧ (turn z i j = 1 → j.val < i.val) := by
  obtain ⟨a,b⟩ := frac_range z i
  obtain ⟨c,d⟩ := frac_range z j
  rw [turn_eq,jump]
  split
  · next h =>
      have e := h.elim le_of_lt (fun h => h.1.le)
      push_cast
      constructor
      · linarith
      exact ⟨by linarith,fun he => by exfalso; linarith⟩
  · next h =>
      push Not at h
      push_cast
      refine ⟨by linarith,by linarith [h.1],fun he => ?_⟩
      exact h.2 (by linarith)

omit [NeZero K] in
lemma top_self (z : Vec K) (i) : top z i i = 0 := by simp [top,jump]
omit [NeZero K] in
lemma turn_self (z : Vec K) (i) : turn z i i = 0 := by simp [turn,top_self]

lemma top_swap (z : Vec K) (hne : i ≠ j) : top z i j + top z j i = -1 := by
  have hn : i.val ≠ j.val := fun h => hne (ZMod.val_injective _ h)
  unfold top jump
  split <;> split <;> grind

lemma turn_swap (z : Vec K) (hne : i ≠ j) : turn z i j + turn z j i = 1 := by
  have he : (top z i j:ℚ)+top z j i = -1 := by exact_mod_cast top_swap z hne
  unfold turn
  linarith

omit [NeZero K] in
lemma bad_irrefl (z : Vec K) (hl : 0 ≤ α) (i) : ¬ bad z α i i := by
  simpa [bad,turn_self] using hl

lemma limited_bad (z : Vec K) (hl : 0 ≤ α) (hu : α < 1) (hs : Spacing K α q) :
    Limited (bad z α) q univ := by
  intro A ha hf
  rcases hs.2.2.2 with he|he
  · simpa only [he,ZMod.card] using card_le_univ A
  rcases A.eq_empty_or_nonempty with hA|hA
  · simp [hA]
  have hd : 0 < 1-α := by linarith
  have sep (i) (hi : i ∈ A) (j) (hj : j ∈ A)
      (e : i ≠ j) (l : frac z i ≤ frac z j) :
      1-α ≤ frac z j-frac z i ∧ frac z j-frac z i ≤ α := by
    have h1 := le_of_not_gt (hf i hi j hj : ¬ α < turn z i j)
    have h2 := le_of_not_gt (hf j hj i hi : ¬ α < turn z j i)
    have h3 := turn_swap z e
    rw [turn_eq z i j,jump] at h1 h3
    split at h1 <;> rename_i h
    · rw [ite_eq_left h] at h3
      push_cast at h1 h3
      constructor <;> linarith
    · rw [ite_eq_right h] at h3
      push_cast at h1 h3
      exfalso; linarith
  obtain ⟨p,hp,hm⟩ := exists_min_image A (frac z) hA
  let h (i : ZMod K) := (frac z i-frac z p)/(1-α)
  have hp' (i) (hi : i ∈ A) : 0 ≤ h i := div_nonneg (sub_nonneg.mpr (hm i hi)) hd.le
  let f (i : ZMod K) := ⌊h i⌋₊
  apply le_trans (b:=(range q).card) _ (by simp)
  apply card_le_card_of_injOn f
  · intro i hi
    have hpi : frac z i-frac z p ≤ α := by
      by_cases e : p=i
      · subst i; rw [sub_self]; exact hl
      exact (sep p hp i hi e (hm i hi)).2
    apply mem_range.mpr
    apply (Nat.floor_lt (hp' i hi)).mpr
    exact (div_lt_iff₀ hd).mpr (by linarith)
  · have strict (i) (hi : i ∈ A) (j) (hj : j ∈ A) (e : i ≠ j)
        (l : frac z i ≤ frac z j) : f i ≠ f j := by
      intro eq
      have h1 : (f i:ℚ) ≤ h i := Nat.floor_le (hp' _ hi)
      have h2 : h j < (f j:ℚ)+1 := Nat.lt_floor_add_one _
      have h3 : h i+1 ≤ h j := by
        have h4 : 1 ≤ (frac z j-frac z i)/(1-α) :=
          (one_le_div hd).mpr (sep i hi j hj e l).1
        unfold h
        rw [show frac z j-frac z p = (frac z i-frac z p)+(frac z j-frac z i) by ring,
          add_div]
        linarith
      rw [eq] at h1
      linarith
    intro i hi j hj eq
    by_contra e
    rcases le_total (frac z i) (frac z j) with h|h
    · exact strict i hi j hj e h eq
    · exact strict j hj i hi (Ne.symm e) h eq.symm

def options (z : Vec K) (α : ℚ) (m : ℕ) (i j : ZMod K) : ℕ :=
  if j=i then 1 else if bad z α i j then m else m+1

abbrev Choices (z : Vec K) (α : ℚ) (m : ℕ) (i : ZMod K) :=
  (j : ZMod K) → Fin (options z α m i j)

abbrev Code (z : Vec K) (α : ℚ) (m : ℕ) := Σ i, Choices z α m i

def decode (u : Code z α m) (j : ZMod K) : ℤ :=
  top z u.1 j - (u.2 j).val

def Within (z : Vec K) (r : ℚ) (x : Point K) :=
  ∀ i j, ((x i:ℚ)-z i)-(x j-z j) ≤ r

def Peak (z : Vec K) (x : Point K) (i : ZMod K) :=
  ∀ j, x j-x i ≤ top z i j

variable {u v : Code z α m}

omit [NeZero K] in
lemma decode_zero (u : Code z α m) : decode u u.1 = 0 := by
  have h := (u.2 u.1).isLt
  simp only [options,ite_true] at h
  rw [decode,top_self]
  omega

omit [NeZero K] in
lemma decode_peak (u : Code z α m) : Peak z (decode u) u.1 := by
  intro j
  rw [decode_zero,decode]
  omega

omit [NeZero K] in
lemma decode_limits (hl : 0 ≤ α) (u : Code z α m) (j : ZMod K) :
    0 ≤ (z j-z u.1)-(decode u j:ℚ) ∧
      (z j-z u.1)-(decode u j:ℚ) ≤ m+α := by
  have h := (u.2 j).isLt
  obtain ⟨a,b,_⟩ := turns z u.1 j
  rw [show (z j-z u.1)-(decode u j:ℚ) =
      turn z u.1 j + (u.2 j).val by unfold turn decode; push_cast; ring]
  refine ⟨add_nonneg a (Nat.cast_nonneg _),?_⟩
  by_cases e : j = u.1
  · subst j
    rw [turn_self]
    simp only [options,ite_true] at h
    rw [show (u.2 u.1).val = 0 by omega]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) m]
  simp only [options,ite_eq_right e] at h
  by_cases eb : bad z α u.1 j
  · simp only [ite_eq_left eb] at h
    have he : ((u.2 j).val:ℚ)+1 ≤ m := by exact_mod_cast h
    linarith
  · simp only [ite_eq_right eb] at h
    have he : ((u.2 j).val:ℚ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ h
    unfold bad at eb
    linarith

omit [NeZero K] in
lemma decode_within (hl : 0 ≤ α) (u : Code z α m) : Within z (m+α) (decode u) :=
  fun i j => by linarith only [(decode_limits hl u i).1,(decode_limits hl u j).2]

lemma decode_unique {d : ℤ} (he : ∀ j, decode u j - decode v j = d) : u=v := by
  have ha : u.1=v.1 := by
    by_contra hn
    linarith only [he u.1,he v.1,decode_peak u v.1,decode_peak v u.1,top_swap z hn]
  rcases u with ⟨a,u⟩
  rcases v with ⟨b,v⟩
  change a=b at ha
  subst b
  have h₀ := he a
  have e₀ : d=0 := by
    have e₁ : decode (Sigma.mk a u : Code z α m) a=0 := decode_zero _
    have e₂ : decode (Sigma.mk a v : Code z α m) a=0 := decode_zero _
    linarith
  have e : u=v := by
    funext j
    apply Fin.ext
    have h := he j
    simp only [decode] at h
    omega
  rw [e]

lemma peak_exists (z : Vec K) (x : Point K) : ∃ i, Peak z x i := by
  let v (i : ZMod K) := (x i:ℚ)-z i
  obtain ⟨p,_,hp⟩ := exists_max_image univ v univ_nonempty
  let A := univ.filter (fun i => v i=v p)
  obtain ⟨i,hi,hm⟩ := exists_min_image A ZMod.val
    (show A.Nonempty from ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have ei := (mem_filter.mp hi).2
  refine ⟨i,fun j => ?_⟩
  have hj := hp j (mem_univ _)
  by_contra! hn
  have he : (top z i j:ℚ)+1 ≤ (x j:ℚ)-x i := by exact_mod_cast hn
  have er := turns z i j
  have h₁ := er.2.1
  unfold turn at h₁
  unfold v at ei hj
  have e : turn z i j = 1 := by unfold turn; linarith
  have ej : v j=v p := by unfold v; linarith
  exact (er.2.2 e).not_ge (hm j (mem_filter.mpr ⟨mem_univ _,ej⟩))

lemma represent (hu : α < 1) {x : Point K} (hx : Within z (m+α) x) :
    ∃ u : Code z α m, ∃ b : ℤ, ∀ j, x j=decode u j+b := by
  obtain ⟨i,hi⟩ := peak_exists z x
  let d (j : ZMod K) := top z i j-(x j-x i)
  have pos (j) : 0 ≤ d j := sub_nonneg.mpr (hi j)
  have small (j) : (d j).toNat < options z α m i j := by
    by_cases e : j=i
    · subst j
      simp [d,top_self,options]
    have he : (d j:ℚ)+turn z i j ≤ m+α := by
      unfold d turn
      push_cast
      linarith only [hx i j]
    rw [options,ite_eq_right e]
    split
    · next h =>
      unfold bad at h
      have h' : d j < (m:ℤ) := by
        exact_mod_cast (show (d j:ℚ) < m by linarith)
      have := pos j
      omega
    · have h' : d j < (m:ℤ)+1 := by
        exact_mod_cast (show (d j:ℚ) < (m:ℚ)+1 by linarith [(turns z i j).1])
      omega
  let u : Code z α m := ⟨i,fun j => ⟨(d j).toNat,small j⟩⟩
  refine ⟨u,x i,fun j => ?_⟩
  change x j = top z i j - ((d j).toNat:ℤ) + x i
  rw [Int.toNat_of_nonneg (pos j)]
  unfold d
  ring

def ratio (m : ℕ) : ℚ := m / ((m:ℚ)+1)
lemma ratio_nonneg (m : ℕ) : 0 ≤ ratio m := by unfold ratio; positivity
lemma ratio_lt (m : ℕ) : ratio m < 1 := (div_lt_one (by positivity)).mpr (by linarith)
lemma ratio_pos {m : ℕ} (hm : 0 < m) : 0 < ratio m := by unfold ratio; positivity

lemma count_choices (z : Vec K) (hl : 0 ≤ α) (m : ℕ) (i : ZMod K) :
    Fintype.card (Choices z α m i) =
      m^(deg (bad z α) univ i)*(m+1)^(K-1-deg (bad z α) univ i) := by
  let P (j : ZMod K) := bad z α i j
  let d := deg (bad z α) univ i
  have e0 : ¬ P i := bad_irrefl z hl i
  have hd : d < K := by
    rw [← ZMod.card K,← card_univ]
    apply card_lt_card
    exact ⟨filter_subset _ _,fun h => e0 (mem_filter.mp (h (mem_univ i))).2⟩
  have e : (m+1)*Fintype.card (Choices z α m i) =
      ∏ j : ZMod K, if P j then m else m+1 := by
    rw [show Fintype.card (Choices z α m i) = ∏ j, options z α m i j by
      simp [Choices,Fintype.card_pi]]
    calc
      _ = (∏ j : ZMod K, if j=i then m+1 else 1) * (∏ j, options z α m i j) :=
        by simp
      _ = _ := by
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro j _
        by_cases h : j=i
        · subst j; simp [options,e0]
        · simp [options,P,h]
  have hdc : (univ.filter (fun j => ¬P j)).card = K-d := by
    have eq := card_filter_add_card_filter_not (s:=univ) P
    rw [card_univ,ZMod.card] at eq
    change d + _ = K at eq
    omega
  rw [prod_ite,prod_const,prod_const,hdc] at e
  change (m+1)*_ = m^d*(m+1)^(K-d) at e
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m+1 by omega)
  rw [e,show K-d = K-1-d+1 by omega,pow_succ]
  unfold d
  ring

lemma term_eq (m : ℕ) {d K : ℕ} (hd : d < K) :
    (m:ℚ)^d*((m:ℚ)+1)^(K-1-d) = ((m:ℚ)+1)^(K-1)*ratio m^d := by
  rw [ratio,div_pow,← mul_div_assoc,eq_div_iff (by positivity),mul_assoc,← pow_add,
    Nat.sub_add_cancel (show d ≤ K-1 by omega)]
  ring

lemma code_weight (z : Vec K) (hl : 0 ≤ α) (m : ℕ) :
    (Fintype.card (Code z α m):ℚ) =
      ((m:ℚ)+1)^(K-1)*value (bad z α) (ratio m) univ := by
  unfold Code
  rw [Fintype.card_sigma,Nat.cast_sum,value,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [count_choices z hl]
  push_cast
  apply term_eq
  apply lt_of_lt_of_eq _ (show (univ : Finset (ZMod K)).card=K by simp [ZMod.card])
  unfold deg
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => bad_irrefl z hl i (mem_filter.mp (h (mem_univ i))).2⟩

lemma total_weight (K m q : ℕ) :
    (total K m q:ℚ) = ((m:ℚ)+1)^(K-1)*boundSum q (ratio m) K := by
  rw [total,Nat.cast_sum,boundSum,mul_sum]
  apply sum_congr rfl
  intro i hi
  push_cast
  exact term_eq _ ((Nat.div_le_self i q).trans_lt (mem_range.mp hi))

lemma code_bound (z : Vec K) (hl : 0 ≤ α) (hu : α < 1)
    (hs : Spacing K α q) (m : ℕ) :
    Fintype.card (Code z α m) ≤ total K m q := by
  suffices h : (Fintype.card (Code z α m):ℚ) ≤ total K m q by exact_mod_cast h
  rw [code_weight z hl,total_weight]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [card_univ,ZMod.card] using weighted (ratio_nonneg m) (ratio_lt m)
    hs.1 (bad_irrefl z hl) (limited_bad z hl hu hs)

lemma code_partition (z : Vec K) (hl : 0 ≤ α) (hu : α < 1)
    (hs : Spacing K α q) (hm : 0 < m) (eq : Fintype.card (Code z α m) = total K m q) :
    ∃ f : ZMod K → ZMod K, (univ.image f).card=q ∧
      (∀ i j, i ≠ j → ¬ bad z α i j → ¬ bad z α j i → f i ≠ f j) ∧
      ∀ i j, bad z α i j → f i = f j ∧ ¬ bad z α j i := by
  have h : (Fintype.card (Code z α m):ℚ) = total K m q := by exact_mod_cast eq
  rw [code_weight z hl,total_weight] at h
  apply full_partition (ratio_pos hm) (ratio_lt _) hs.1 (bad_irrefl z hl)
    (limited_bad z hl hu hs) (by simpa only [ZMod.card] using hs.2.1)
  rw [ZMod.card]
  exact mul_left_cancel₀ (by positivity) h

def grid (K q : ℕ) [NeZero K] : Vec K := fun i => (i.val%q:ℕ)/(q:ℚ)

lemma grid_range (hq : 0 < q) (i : ZMod K) :
    0 ≤ grid K q i ∧ grid K q i < 1 := by
  unfold grid
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt _ hq)⟩

lemma grid_fraction (hq : 0 < q) (i : ZMod K) :
    frac (grid K q) i = grid K q i := by
  rw [frac,Int.floor_eq_zero_iff.mpr (grid_range hq i)]
  simp

lemma bad_grid (hs : Spacing K α q) (hu : α < 1) (i j : ZMod K) :
    bad (grid K q) α i j ↔ i.val%q=j.val%q ∧ j.val < i.val := by
  have hq := hs.1
  have hp : 0 < (q:ℚ) := by positivity
  rw [bad,turn_eq,jump,grid_fraction hq,grid_fraction hq]
  rcases lt_trichotomy (i.val%q) (j.val%q) with hl|hl|hl
  · have he : grid K q i < grid K q j :=
      (div_lt_div_iff_of_pos_right hp).mpr (by exact_mod_cast hl)
    have ej := Nat.mod_lt j.val hq
    have h : grid K q j-grid K q i ≤ α := by
      unfold grid
      rw [← sub_div,div_le_iff₀ hp]
      have eb : ((j.val%q:ℕ):ℚ)+1 ≤ q := by exact_mod_cast ej
      linarith only [hs.2.2.1,eb,Nat.cast_nonneg (α:=ℚ) (i.val%q)]
    simp [he,hl.ne,not_lt.mpr h]
  · have he : grid K q i = grid K q j := by simp [grid,hl]
    rw [he,sub_self]
    by_cases h : i.val ≤ j.val
    · simp [h,not_lt.mpr h,show 0 ≤ α by
        have e : (1:ℚ) ≤ q := by exact_mod_cast hq
        nlinarith [hs.2.2.1]]
    · simp [h,hl,lt_of_not_ge h,hu]
  · have he : grid K q j < grid K q i :=
      (div_lt_div_iff_of_pos_right hp).mpr (by exact_mod_cast hl)
    have h : grid K q j-grid K q i+1 ≤ α := by
      unfold grid
      rw [← sub_div,← le_sub_iff_add_le,div_le_iff₀ hp]
      have eb : ((j.val%q:ℕ):ℚ)+1 ≤ (i.val%q:ℕ) := by exact_mod_cast hl
      linarith only [hs.2.2.1,eb]
    simp [not_lt.mpr he.le,he.ne',hl.ne',not_lt.mpr h]

lemma grid_deg (hs : Spacing K α q) (hu : α < 1) (i : ZMod K) :
    deg (bad (grid K q) α) univ i = i.val/q := by
  have hq := hs.1
  have repr (j : ZMod K) (h : bad (grid K q) α i j) :
      j.val = i.val%q + q*(j.val/q) := by
    rw [(bad_grid hs hu _ _).mp h |>.1,Nat.mod_add_div]
  unfold deg
  apply Eq.trans _ (card_range _)
  apply card_bij (fun (j : ZMod K) _ => j.val/q)
  · intro j hj
    have e := (mem_filter.mp hj).2
    have l := ((bad_grid hs hu _ _).mp e).2
    apply mem_range.mpr
    by_contra! h
    have hh := Nat.mul_le_mul_left q h
    have := repr j e
    have := Nat.mod_add_div i.val q
    omega
  · intro a ha b hb he
    apply ZMod.val_injective
    exact (repr _ (mem_filter.mp ha).2).trans
      ((congrArg (fun t => i.val%q+q*t) he).trans (repr _ (mem_filter.mp hb).2).symm)
  · intro a ha
    let j := i.val%q+q*a
    have hj : j < i.val := by
      have e := Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hq
      unfold j
      have := Nat.mod_add_div i.val q
      omega
    have ej : (j:ZMod K).val=j := ZMod.val_natCast_of_lt (hj.trans i.val_lt)
    refine ⟨(j:ZMod K),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [bad_grid hs hu,ej]
      exact ⟨by simp [j],hj⟩
    · rw [ej]
      unfold j
      rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq),zero_add]

lemma grid_count (hs : Spacing K α q) (hu : α < 1) (hl : 0 ≤ α) (m : ℕ) :
    Fintype.card (Code (grid K q) α m) = total K m q := by
  unfold Code total
  rw [Fintype.card_sigma]
  apply sum_bij (fun (i : ZMod K) _ => i.val)
  · exact fun i _ => mem_range.mpr i.val_lt
  · exact fun _ _ _ _ h => ZMod.val_injective _ h
  · exact fun i hi => ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro i _
    rw [count_choices _ hl,grid_deg hs hu]

lemma lattice_upper (hl : 0 ≤ α) (hu : α < 1) (hs : Spacing K α q)
    (m : ℕ) (z : Vec K) (A : Finset (Point K)) (ha : Inside z (m+α) A) :
    A.card ≤ total K m q := by
  have ex (x) (hx : x ∈ A) : ∃ u : Code z α m, ∃ b : ℤ, ∀ j, x j=decode u j+b :=
    represent hu (ha x hx).2
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have : Nonempty (Code z α m) := ⟨(ex x hx).choose⟩
  choose! f b hf using ex
  apply le_trans _ (code_bound z hl hu hs m)
  rw [← card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro x hx y hy h
  funext j
  have e := hf x hx j
  have e0 := hf x hx 0
  rw [h] at e e0
  linarith only [e,e0,hf y hy j,hf y hy 0,(ha x hx).1,(ha y hy).1]

def normalize (u : Code z α m) : Point K := fun j => decode u j-decode u 0

lemma lattice_attain (hl : 0 ≤ α) (hu : α < 1) (hs : Spacing K α q) (m : ℕ) :
    ∃ (z : Vec K) (A : Finset (Point K)), Inside z (m+α) A ∧ A.card = total K m q := by
  let z := grid K q
  let f : Code z α m → Point K := normalize
  have hi : Function.Injective f := by
    intro u v h
    apply decode_unique (d:=decode u 0-decode v 0)
    intro j
    have he := congrFun h j
    unfold f normalize at he
    omega
  refine ⟨z,univ.image f,?_,?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    refine ⟨sub_self _,fun i j => ?_⟩
    unfold f normalize
    push_cast
    linarith only [decode_within hl u i j]
  · rw [card_image_of_injective _ hi,card_univ]
    exact grid_count hs hu hl m

/-! ## Applying the count to cyclic inversion -/

variable [NeZero n] {w : Vec n} {a : ZMod n}

lemma row_code (hn : 3 ≤ n) (hu : α < 1)
    (hA : (row K w ((m+α)/2) a).Nonempty) :
    ∃ (z : Vec K) (f : Load n → Code z α m),
      Set.InjOn f ↑(row K w ((m+α)/2) a) ∧
      (∀ x ∈ row K w ((m+α)/2) a, ∀ y ∈ row K w ((m+α)/2) a,
        ∃ d : ℤ, ∀ t : ℤ, score x t - score y t = decode (f x) t-decode (f y) t+d) := by
  let A := row K w ((m+α)/2) a
  let s (x : Load n) (i : ZMod K) : ℤ := score x i.val
  let h (x : Load n) (i : ZMod K) := (s x i:ℚ)+off w x
  have center (i : ZMod K) : ∃ r : ℚ, ∀ x ∈ A, 0 ≤ h x i-r ∧ h x i-r ≤ m+α := by
    obtain ⟨y,hy,hm⟩ := exists_min_image A (fun x => h x i) hA
    refine ⟨h y i,fun x hx => ⟨sub_nonneg.mpr (hm x hx),?_⟩⟩
    exact (score_bound hn hx hy i.val).trans (by linarith)
  choose z hz using center
  have rep (x) (hx : x ∈ A) : ∃ u : Code z α m, ∃ b : ℤ, ∀ j, s x j=decode u j+b := by
    apply represent hu
    intro i j
    have hi := (hz i x hx).2
    have hj := (hz j x hx).1
    unfold h at hi hj
    linarith
  obtain ⟨p,hp⟩ := hA
  have : Nonempty (Code z α m) := ⟨(rep p hp).choose⟩
  choose! f b hf using rep
  refine ⟨z,f,?_,?_⟩
  · intro x hx y hy he
    apply score_inj hn hx hy (d:=b x-b y)
    intro i
    change s x i-s y i=_
    rw [hf x hx,hf y hy,he]
    ring
  · intro x hx y hy
    refine ⟨b x-b y,fun t => ?_⟩
    rw [(score_profile hn hx).reduce (score_profile hn hy)]
    change s x t - s y t = _
    rw [hf x hx,hf y hy]
    ring

lemma all_rows (hn : 3 ≤ n) (hl : 0 ≤ α) (hu : α < 1) (hs : Spacing K α q)
    (m : ℕ) (w : Vec n) (a : ZMod n) :
    (row K w ((m+α)/2) a).card ≤ total K m q := by
  rcases (row K w ((m+α)/2) a).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨z,f,hf,_⟩ := row_code hn hu he
  apply le_trans _ (code_bound z hl hu hs m)
  rw [← card_univ]
  exact card_le_card_of_injOn f (fun _ _ => mem_univ _) hf

def cut {Y : Type} [DecidableEq Y] (f : ZMod K → Y) (i : ZMod K) : ℕ :=
  if f i=f (i+1) then 0 else 1

omit [NeZero n] in
lemma many_changes {Y : Type} [DecidableEq Y] (f : ZMod K → Y)
    (hf : (univ.image f).card=q) (hq : 1 < q) : q ≤ ∑ i, cut f i := by
  let B := univ.filter (fun i => f i ≠ f (i+1))
  have sub : univ.image f ⊆ B.image f := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    by_contra hn
    have step (i) (h : f i=f x) : f (i+1)=f x := by
      by_contra e
      exact hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun h' => e (h'.symm.trans h)⟩,h⟩)
    have all (k : ℕ) : f (x+k)=f x := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ,← add_assoc]; exact step _ ih
    have c (i) : f i=f x := by
      simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using all (i-x).val
    have he : univ.image f ⊆ {f x} :=
      image_subset_iff.mpr (fun i _ => mem_singleton.mpr (c i))
    have hc := card_le_card he
    simp only [hf,card_singleton] at hc
    omega
  calc
    q = (univ.image f).card := hf.symm
    _ ≤ (B.image f).card := card_le_card sub
    _ ≤ B.card := card_image_le
    _ = _ := by
      unfold B cut
      rw [card_eq_sum_ones,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases e : f i=f (i+1) <;> simp [e]

def dropCost (z : Vec K) (α : ℚ) (m : ℕ) (i j : ZMod K) : ℤ :=
  (m:ℤ) - (if bad z α i j then 1 else 0) - top z i j

omit [NeZero K] in
lemma last_code (z : Vec K) (α : ℚ) (hm : 0 < m) (i : ZMod K) :
    ∃ u : Code z α m, decode u i=0 ∧
      ∀ j, i ≠ j → decode u j = -dropCost z α m i j := by
  have hp (j) : 0 < options z α m i j := by
    unfold options
    split_ifs <;> omega
  let u : Code z α m := ⟨i,fun j => ⟨options z α m i j - 1,by have := hp j; omega⟩⟩
  refine ⟨u,decode_zero u,fun j hn => ?_⟩
  change top z i j - ((options z α m i j-1:ℕ):ℤ) = _
  rw [options,ite_eq_right (Ne.symm hn),dropCost]
  split <;> omega

lemma edge_cost (z : Vec K) {f : ZMod K → ZMod K}
    (h₁ : ∀ i j, i ≠ j → ¬ bad z α i j → ¬ bad z α j i → f i ≠ f j)
    (h₂ : ∀ i j, bad z α i j → f i = f j ∧ ¬ bad z α j i)
    (i : ZMod K) (m : ℕ) (hn : i ≠ i+1) :
    dropCost z α m i (i+1) + dropCost z α m (i+1) i = 2*(m:ℤ)+cut f i := by
  have e := top_swap z hn
  unfold dropCost cut
  by_cases h : bad z α i (i+1)
  · simp only [h,(h₂ _ _ h).1,(h₂ _ _ h).2,ite_true,ite_false,Nat.cast_zero]
    omega
  by_cases h' : bad z α (i+1) i
  · simp only [h,h',(h₂ _ _ h').1.symm,ite_true,ite_false,Nat.cast_zero]
    omega
  simp only [h,h',h₁ _ _ hn h h',ite_false,Nat.cast_one]
  omega

lemma cost_sum (hn : 3 ≤ n) (hk : 2 ≤ K) (hm : 0 < m)
    (f : Load n → Code z α m)
    (full : ∀ u : Code z α m, ∃ x ∈ row K w ((m+α)/2) a, f x=u)
    (rel : ∀ x ∈ row K w ((m+α)/2) a, ∀ y ∈ row K w ((m+α)/2) a,
      ∃ d : ℤ, ∀ t : ℤ, score x t - score y t = decode (f x) t-decode (f y) t+d)
    {b : Load n} (hb : b ∈ row K w ((m+α)/2) a) :
    (∑ i, (dropCost z α m i (i+1)+dropCost z α m (i+1) i)) ≤ (n:ℤ) := by
  have : Fact (1 < K) := ⟨hk⟩
  let p (i : ZMod K) := decode (f b) i
  let D := dropCost z α m
  have localCost (i : ZMod K) :
      D i (i+1)+D i (i-1) ≤ bend (score b) i.val -
        (p (i+1)-2*p i+p (i-1)) := by
    obtain ⟨u,hu,he⟩ := last_code z α hm i
    obtain ⟨x,hx,ex⟩ := full u
    obtain ⟨d,hd⟩ := rel _ hx _ hb
    have e (t : ℤ) : score x t-score b t = decode u t-p t+d := by
      rw [hd,ex]
    have a₀ := e i.val
    have a₁ := e ((i.val:ℤ)+1)
    have a₂ := e ((i.val:ℤ)-1)
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_add,Int.cast_sub,
      Int.cast_one,hu,he (i+1) (by simp),he (i-1) (Ne.symm (by simp))] at a₀ a₁ a₂
    have h := (score_profile hn hx).nonneg i.val
    unfold bend at h ⊢
    unfold D
    linarith only [h,a₀,a₁,a₂]
  have ep : (∑ i, p (i+1))=∑ i,p i := Equiv.sum_comp (Equiv.addRight 1) p
  have em : (∑ i, p (i-1))=∑ i,p i := Equiv.sum_comp (Equiv.subRight 1) p
  have ec : (∑ i, D (i+1) i) = ∑ i, D i (i-1) := by
    simpa only [Equiv.coe_addRight,add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight (1:ZMod K)) (fun i => D i (i-1))
  have e := sum_le_sum (s:=univ) (fun i _ => localCost i)
  rw [sum_add_distrib,sum_sub_distrib,(score_profile hn hb).sum_bend,
    sum_add_distrib,sum_sub_distrib,ep,em,← mul_sum] at e
  change (∑ i, (D i (i+1)+D (i+1) i)) ≤ _
  rw [sum_add_distrib,ec]
  linarith only [e]

lemma positive_threshold (hn : 3 ≤ n) (hk : 2 ≤ K) (hm : 0 < m)
    (hl : 0 ≤ α) (hu : α < 1) (hs : Spacing K α q)
    (he : (row K w ((m+α)/2) a).card = total K m q) :
    threshold K m q ≤ n := by
  let A := row K w ((m+α)/2) a
  have hA : A.Nonempty := by
    apply card_pos.mp
    rw [show A.card = total K m q from he,total]
    exact sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (by omega))
  obtain ⟨z,f,hf,rel⟩ := row_code hn hu hA
  have eq : Fintype.card (Code z α m) = total K m q := by
    refine le_antisymm (code_bound z hl hu hs m) ?_
    rw [← he,← card_univ]
    exact card_le_card_of_injOn f (fun _ _ => mem_univ _) hf
  have full : ∀ u : Code z α m, ∃ x ∈ A, f x=u := by
    have ec : A.image f=univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_image_of_injOn hf,card_univ,eq]; exact he.ge)
    exact fun u => mem_image.mp (ec.symm ▸ mem_univ u : u ∈ A.image f)
  obtain ⟨b,hb⟩ := hA
  have bd := cost_sum hn hk hm f full rel hb
  obtain ⟨g,hg,g₁,g₂⟩ := code_partition z hl hu hs hm eq
  have : Fact (1 < K) := ⟨hk⟩
  have e (i : ZMod K) (_hi : i ∈ univ) := edge_cost z g₁ g₂ i m (by simp)
  rw [sum_congr rfl e,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card,
    mul_comm (K:ℤ),← Nat.cast_sum] at bd
  have lower : 2*m*K+(∑ i, cut g i) ≤ n := by exact_mod_cast bd
  unfold threshold
  apply le_trans _ lower
  apply Nat.add_le_add_left
  split
  · omega
  · next h => exact many_changes g hg (by have := hs.1; omega)

lemma necessary (hn : 3 ≤ n) (hl : 0 ≤ α) (hu : α < 1)
    (hs : Spacing K α q) (he : (row K w ((m+α)/2) a).card = total K m q) :
    K=1 ∨ threshold K m q ≤ n := by
  by_cases hk : K=1
  · exact Or.inl hk
  right
  by_cases hm : m=0
  · subst m
    have ht : total K 0 q = q := by
      calc
        _ = ∑ i ∈ range K, if i < q then 1 else (0:ℕ) := by
          unfold total
          apply sum_congr rfl
          intro i _
          by_cases h : i < q
          · simp [h,Nat.div_eq_of_lt h]
          · have hd : 0 < i/q := Nat.div_pos (le_of_not_gt h) hs.1
            simp [h,zero_pow hd.ne']
        _ = q := by
          rw [← sum_filter,show ((range K).filter (fun i => i<q))=range q by
            ext i
            simp only [mem_filter,mem_range]
            exact and_iff_right_of_imp (fun h => lt_of_lt_of_le h hs.2.1)]
          simp
    rw [ht] at he
    have eq : q ≤ n := by
      apply le_trans he.ge
      apply le_trans _ (show (univ : Finset (ZMod n)).card ≤ n by simp [ZMod.card])
      apply card_le_card_of_injOn (pick w) (fun _ _ => mem_univ _)
      intro x hx y hy e
      obtain ⟨hx',ex⟩ := row_parts hx
      obtain ⟨hy',ey⟩ := row_parts hy
      exact strict_inj hn (by push_cast; linarith) hx' hy' (ex.trans ey.symm)
        (pick_mem w x) (e.symm ▸ pick_mem w y)
    unfold threshold
    split <;> simp [eq]
  exact positive_threshold hn (by have := NeZero.pos K; omega) (Nat.pos_of_ne_zero hm)
    hl hu hs he

lemma sorted_grid (K q : ℕ) [NeZero K] :
    ∃ σ : Equiv.Perm (ZMod K), ∀ i j, i.val ≤ j.val →
      (σ i).val%q ≤ (σ j).val%q := by
  let e : ZMod K ≃ Fin K := {
    toFun := fun i => ⟨i.val,i.val_lt⟩
    invFun := fun j => (j.val:ZMod K)
    left_inv := fun i => ZMod.natCast_zmod_val _
    right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
  let g (j : Fin K) := j.val%q
  let σ := Tuple.sort g
  refine ⟨e.trans (σ.trans e.symm),fun i j h => ?_⟩
  change (↑(σ (e i)).val : ZMod K).val%q ≤ (↑(σ (e j)).val : ZMod K).val%q
  rw [ZMod.val_natCast_of_lt (σ (e i)).isLt,ZMod.val_natCast_of_lt (σ (e j)).isLt]
  exact Tuple.monotone_sort g (show e i ≤ e j from h)

/-! ## Realizing the necessary curvature with nonnegative sources -/

def descent (g : ZMod K → ℕ) (i j : ZMod K) : ℕ := if g j < g i then 1 else 0
def need (g : ZMod K → ℕ) (m : ℕ) (i : ZMod K) :=
  2*m + descent g i (i+1) + descent g i (i-1)

lemma need_le (g : ZMod K → ℕ) (hg : ∀ i, g i < q)
    (hm : ∀ i j, i.val ≤ j.val → g i ≤ g j) (m : ℕ) :
    ∑ i, need g m i ≤ threshold K m q := by
  have hm' (i : ZMod K) (hi : i ≠ -1) : g i ≤ g (i+1) := by
    have he : ((i.val+1:ℕ):ZMod K)=i+1 := by simp
    have hl : i.val+1 < K := by
      by_contra! h
      have eq : i.val+1=K := by have := i.val_lt; omega
      rw [eq,ZMod.natCast_self] at he
      exact hi (eq_neg_of_add_eq_zero_left he.symm)
    apply hm
    rw [← he,ZMod.val_natCast_of_lt hl]
    omega
  have hc (i : ZMod K) :
      cut g i + g i ≤ g (i+1) + (if i=(-1:ZMod K) then (if q=1 then 0 else q) else 0) := by
    have hi := hg i
    have hj := hg (i+1)
    unfold cut
    by_cases h : i=(-1:ZMod K)
    · split_ifs <;> omega
    · have := hm' i h
      split_ifs <;> omega
  have eg : (∑ i,g (i+1))=∑ i,g i := Equiv.sum_comp (Equiv.addRight 1) g
  have hc' := sum_le_sum (s:=univ) (fun i _ => hc i)
  rw [sum_add_distrib,sum_add_distrib,eg,
    sum_ite_eq',ite_eq_left (mem_univ _)] at hc'
  have hshift : (∑ i, descent g i (i-1))=∑ i, descent g (i+1) i := by
    symm
    simpa only [Equiv.coe_addRight,add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight (1:ZMod K)) (fun i => descent g i (i-1))
  have he (i : ZMod K) (_ : i ∈ univ) :
      descent g i (i+1) + descent g (i+1) i = cut g i := by
    unfold descent cut
    split_ifs <;> omega
  unfold need threshold
  rw [sum_add_distrib,sum_add_distrib,hshift,add_assoc,← sum_add_distrib,
    sum_congr rfl he,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm K]
  apply Nat.add_le_add_left
  rw [Nat.add_comm (∑ i,g i)] at hc'
  exact Nat.le_of_add_le_add_right hc'

lemma unit_kink (K : ℕ) [NeZero K] : 1 ≤ bend (dual (triangle K)) 0 := by
  have ht := triangle_profile K
  have r : slope (triangle K) 0 = 0 := by simp [slope,triangle]
  obtain ⟨i,hi,_⟩ := ht.opt 0
  have es := ht.support (i:=0) ((ht.mono (show 0-1 ≤ (0:ℤ) by omega)).trans_eq r)
    r.ge i
  have e₀ : triangle K 0 = 0 := by simp [triangle]
  have e₁ : triangle K 1 = 0 := by simp [triangle]
  have a := ht.lower 1 1
  have b := ht.lower (-1) 0
  rw [bend,zero_add,zero_sub]
  linarith only [es,e₀,e₁,hi,a,b]

omit [NeZero n] in
lemma lift_budget (w : ZMod K → ℕ) (hw : ∑ i,w i ≤ n) :
    ∃ (B : Curve) (c : ℤ), Profile K n c B ∧ ∀ t : ℤ, (w t:ℤ) ≤ bend B t := by
  let d : ZMod K → ℕ := fun i => w i + if i=0 then n-∑ j,w j else 0
  have hd : ∑ i,d i = n := by
    unfold d
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
    omega
  let U := dual (triangle K)
  let B : Curve := fun t => ∑ i, (d i:ℤ)*U (t-i.val)
  let c : ℤ := ∑ i, (d i:ℤ)*(K-(i.val:ℤ))
  have hp : Profile K 1 K U := by
    simpa only [Nat.cast_one,one_mul,sub_zero] using (triangle_profile K).dual_profile
  have eb (t : ℤ) : bend B t=∑ i,(d i:ℤ)*bend U (t-i.val) := by
    unfold bend B
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show t+1-i.val=t-i.val+1 by ring,show t-1-i.val=t-i.val-1 by ring]
    ring
  have hb (t : ℤ) : (w t:ℤ) ≤ bend B t := by
    let a := (t : ZMod K)
    have hzero : ((t-a.val:ℤ):ZMod K)=0 := by simp [a]
    have eq : bend U 0 = bend U (t-a.val) := by
      have he := hp.source_hit (t-a.val)
      rw [hzero] at he
      have hh := hp.source_hit 0
      rw [Int.cast_zero] at hh
      exact hh.symm.trans he
    rw [eb]
    apply le_trans _ (single_le_sum
      (f:=fun i : ZMod K => (d i:ℤ)*bend U (t-i.val))
      (fun i _ => mul_nonneg (by positivity) (hp.nonneg _)) (mem_univ a))
    rw [← eq]
    have hw' : (w t:ℤ) ≤ d a := by unfold d a; omega
    exact hw'.trans (le_mul_of_one_le_right (by positivity) (unit_kink K))
  refine ⟨B,c,⟨fun t => le_trans (by positivity) (hb t),?_⟩,hb⟩
  intro t
  have ht : (∑ i, (d i:ℤ))*t = n*t := by rw [← Nat.cast_sum,hd]
  rw [← ht]
  unfold B c
  rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show t+K-i.val=t-i.val+K by ring,hp.shift]
  push_cast
  ring

def deform (B : Curve) (σ : Equiv.Perm (ZMod K)) (u : Code z α m)
    (t : ℤ) : ℤ := B t + decode u (σ t)

lemma grid_move (hs : Spacing K α q) (hl : 0 ≤ α) (hu : α < 1)
    (σ : Equiv.Perm (ZMod K)) (u : Code (grid K q) α m) (i j : ZMod K) :
    decode u (σ i)-decode u (σ j) ≤
      m + (descent (fun k => (σ k).val%q) i j:ℤ) := by
  have he := decode_within hl u (σ i) (σ j)
  unfold descent
  split
  · push_cast
    have ha := (grid_range hs.1 (σ i)).2
    have hb := (grid_range hs.1 (σ j)).1
    have e : decode u (σ i)-decode u (σ j) < (m:ℤ)+2 := by
      exact_mod_cast (show (decode u (σ i):ℚ)-decode u (σ j) < (m:ℚ)+2 by linarith)
    omega
  · next h =>
    have h' : grid K q (σ i) ≤ grid K q (σ j) :=
      div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt h) (by positivity)
    have e : decode u (σ i)-decode u (σ j) < (m:ℤ)+1 := by
      exact_mod_cast (show (decode u (σ i):ℚ)-decode u (σ j) < (m:ℚ)+1 by linarith)
    omega

omit [NeZero n] in
lemma deformation (hs : Spacing K α q) (hl : 0 ≤ α) (hu : α < 1)
    (σ : Equiv.Perm (ZMod K)) {B : Curve} {c : ℤ}
    (hb : Profile K n c B)
    (hw : ∀ t : ℤ, (need (fun j => (σ j).val%q) m t:ℤ) ≤ bend B t)
    (u : Code (grid K q) α m) : Profile K n c (deform B σ u) := by
  constructor
  · intro t
    have ht := hw t
    unfold need bend at ht
    unfold bend deform
    rw [Int.cast_add,Int.cast_sub,Int.cast_one]
    push_cast at ht
    linarith only [ht,grid_move hs hl hu σ u t ((t:ZMod K)+1),
      grid_move hs hl hu σ u t ((t:ZMod K)-1)]
  · intro t
    unfold deform
    rw [hb.shift,Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero]
    ring

lemma moved_inj (σ : Equiv.Perm (ZMod K)) {B : Curve} {c : ℤ}
    (hp : Profile K n c (deform B σ u)) (hp' : Profile K n c (deform B σ v))
    {d : ℚ} (h : ∀ i : ℤ, (dual (deform B σ u) i:ℚ)-dual (deform B σ v) i=d) :
    u=v := by
  let a := dual (deform B σ u) 0-dual (deform B σ v) 0
  have e (i : ℤ) : dual (deform B σ u) i-dual (deform B σ v) i=a := by
    unfold a
    exact_mod_cast ((h i).trans (h 0).symm)
  have he := hp.dual_profile.constant hp'.dual_profile e
  rw [hp.involution,hp'.involution] at he
  symm
  apply decode_unique (d:=a)
  intro j
  have ht := he (σ.symm j).val
  simp only [deform,Int.cast_natCast,ZMod.natCast_zmod_val,Equiv.apply_symm_apply] at ht
  omega

lemma attain_from_profiles (hn : 3 ≤ n) (hl : 0 ≤ α)
    (σ : Equiv.Perm (ZMod K)) {B : Curve} {c : ℤ}
    (hb : Profile K n c B) (hp : ∀ u : Code z α m, Profile K n c (deform B σ u))
    (hc : Nonempty (Code z α m)) :
    ∃ (w : Vec n) (a : ZMod n), Fintype.card (Code z α m) ≤
      (row K w ((m+α)/2) a).card := by
  let b := source n (dual B)
  let G (u : Code z α m) := dual (deform B σ u)
  let h (u : Code z α m) := z u.1
  have ex (u : Code z α m) :
      ∃ x : Load n, units x = K ∧ label x = label b ∧
        ∃ d : ℚ, ∀ i : ℤ, scan x i = scan b i + (G u i - dual B i : ℤ) + d :=
    (hp u).dual_profile.signal hb.dual_profile hn
  choose f fm fl d hd using ex
  have inj : Function.Injective f := by
    intro u v e
    apply moved_inj σ (hp u) (hp v) (d:=d v-d u)
    intro i
    have ea := hd u i
    have eb := hd v i
    rw [e,Int.cast_sub] at ea
    rw [Int.cast_sub] at eb
    change (G u i:ℚ)-G v i=_
    linarith
  let a (u : Code z α m) (i : ZMod n) := scan (f u) i-d u-h u
  have interval (u v : Code z α m) (i : ZMod n) : a u i-a v i ≤ m+α := by
    have primal (t : ℤ) : (deform B σ v t:ℚ)-deform B σ u t ≤ m+α+h u-h v := by
      unfold deform h
      push_cast
      linarith only [(decode_limits hl v (σ t)).1,(decode_limits hl u (σ t)).2]
    have rev : (G u i.val:ℚ)-G v i.val ≤ m+α+h u-h v :=
      (hp v).reverse (hp u) primal _
    have ea := hd u i.val
    have eb := hd v i.val
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val] at ea eb
    unfold a
    linarith only [rev,ea,eb]
  have center (i : ZMod n) : ∃ r : ℚ, ∀ u, 0 ≤ a u i-r ∧ a u i-r ≤ m+α := by
    obtain ⟨v,_,hv⟩ := exists_min_image univ (fun u => a u i) univ_nonempty
    exact ⟨a v i,fun u => ⟨sub_nonneg.mpr (hv u (mem_univ _)),interval _ _ _⟩⟩
  choose w hw using center
  refine ⟨w,label b,?_⟩
  rw [← card_univ]
  apply card_le_card_of_injOn f _ inj.injOn
  intro u _
  refine mem_filter.mpr ⟨(mem_list _ _ _ _).mpr ⟨fm u,(fits_iff _ _ _).mpr ?_⟩,fl u⟩
  intro i j
  have he := (hw i u).2
  have hb' := (hw j u).1
  unfold a at he hb'
  linarith

lemma total_pos (m q : ℕ) (K : ℕ) [NeZero K] : 0 < total K m q := by
  unfold total
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨0,mem_range.mpr (NeZero.pos K),?_⟩
  rw [Nat.zero_div,pow_zero]
  positivity

lemma sufficient (hn : 3 ≤ n) (hl : 0 ≤ α) (hu : α < 1)
    (hs : Spacing K α q) (m : ℕ) (h : K=1 ∨ threshold K m q ≤ n) :
    ∃ (w : Vec n) (a : ZMod n), (row K w ((m+α)/2) a).card = total K m q := by
  rcases h with h|h
  · subst K
    let b : Load n := fun i => if i=0 then 1 else 0
    refine ⟨scan b,label b,le_antisymm (all_rows hn hl hu hs m _ _) ?_⟩
    rw [show total 1 m q = 1 by simp [total]]
    apply card_pos.mpr
    refine ⟨b,mem_filter.mpr ⟨(mem_list _ _ _ _).mpr ⟨?_,(fits_iff _ _ _).mpr ?_⟩,rfl⟩⟩
    · simp [units,b]
    · intro i j
      simp only [sub_self]
      positivity
  obtain ⟨σ,hσ⟩ := sorted_grid K q
  let g (i : ZMod K) := (σ i).val%q
  have cost := need_le g (fun _ => Nat.mod_lt _ hs.1) hσ m
  obtain ⟨B,c,hb,hw⟩ := lift_budget (need g m) (cost.trans h)
  have hp := deformation hs hl hu σ hb hw
  have hc : Nonempty (Code (grid K q) α m) := Fintype.card_pos_iff.mp
    (by rw [grid_count hs hu hl]; exact total_pos _ _ _)
  obtain ⟨w,a,ha⟩ := attain_from_profiles hn hl σ hb hp hc
  rw [grid_count hs hu hl] at ha
  exact ⟨w,a,le_antisymm (all_rows hn hl hu hs m w a) ha⟩

theorem solution : ScanPolytropeTarget := by
  intro K _ α hl hu
  refine ⟨spacing_exists K hl hu,fun q hs m => ?_⟩
  refine ⟨lattice_upper hl hu hs m,lattice_attain hl hu hs m,?_⟩
  intro n _ hn
  refine ⟨all_rows hn hl hu hs m,⟨?_,sufficient hn hl hu hs m⟩⟩
  rintro ⟨w,a,h⟩
  exact necessary hn hl hu hs h

end ScanPolytrope
