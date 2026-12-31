module

public import RampFamily.Target
import Mathlib.Tactic

@[expose] public section

namespace RampFamily

open Finset
variable {m : ℕ} [NeZero m] {a b r s u v : ZMod m}

/- Least representatives of a close difference form another ramp. -/

lemma close_sub (h : Close a r b s) :
    ∃ t : ZMod m, ∃ c : ℤ, ∀ i, row a r i - row b s i = row (a-b) t i + c := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => row a r i - row b s i) univ_nonempty
  let c := row a r j - row b s j
  refine ⟨-(a-b)*j,c,?_⟩
  intro i
  let e := row a r i - row b s i - c
  have hn : 0 ≤ e := sub_nonneg.mpr (hj i (mem_univ _))
  have hu : e < m := h i j
  have he : (e : ZMod m) = (a-b)*i + -(a-b)*j := by
    unfold e c row
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  have hv : e = row (a-b) (-(a-b)*j) i := by
    rw [row, ← he, ZMod.val_intCast, Int.emod_eq_of_lt hn hu]
  exact sub_eq_iff_eq_add.mp hv

omit [NeZero m] in
lemma close_symm (h : Close a r b s) : Close b s a r := by
  intro i j
  linarith only [h j i]

omit [NeZero m] in
lemma close_shift (h : Close a r b s) (z : ZMod m) :
    Close a (a*z+r) b (b*z+s) := by
  intro i j
  have e := h (i+z) (j+z)
  simpa only [row,mul_add,add_assoc] using e

omit [NeZero m] in
lemma close_reindex (h : Close a r b s) (z : ZMod m) :
    Close (a*z) r (b*z) s := by
  intro i j
  simpa only [row,mul_assoc] using h (z*i) (z*j)

/- A double difference in two directions consists of at most two
opposite spikes whenever one direction is an inverse or a period. -/

def mix (f : ZMod m → ℤ) (u v i : ZMod m) :=
  (f (i+v+u)-f (i+v)) - (f (i+u)-f i)

omit [NeZero m] in
lemma mix_swap (f : ZMod m → ℤ) (u v i : ZMod m) :
    mix f u v i = mix f v u i := by
  unfold mix
  rw [add_right_comm i v u]
  ring

def elementary (a u : ZMod m) : Prop := a*u=0 ∨ a*u=1 ∨ a*u = -1

lemma direction (hm : 2 ≤ m) (a : ZMod m) :
    ∃ u, 0 < u.val ∧ 2*u.val ≤ m ∧ elementary a u := by
  have ex : ∃ t : ZMod m, t ≠ 0 ∧ (a*t=0 ∨ a*t=1) := by
    by_cases h : Function.Injective (fun x => a*x)
    · obtain ⟨t,ht⟩ := Finite.surjective_of_injective h 1
      have h1 : (1 : ZMod m) ≠ 0 := by
        let : Fact (1 < m) := ⟨hm⟩
        exact one_ne_zero
      exact ⟨t,fun e => h1 (ht.symm.trans (by rw [e]; simp)),.inr ht⟩
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨x,y,e,hne⟩ := h
      exact ⟨x-y,sub_ne_zero.mpr hne,.inl (by rw [mul_sub,e,sub_self])⟩
  obtain ⟨t,ht,he⟩ := ex
  have hp := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero t).mp ht)
  by_cases h : 2*t.val ≤ m
  · exact ⟨t,hp,h,he.imp_right Or.inl⟩
  have hu := ZMod.val_lt t
  refine ⟨-t,?_,?_,?_⟩
  · rw [ZMod.neg_val,ite_eq_right ht]; omega
  · rw [ZMod.neg_val,ite_eq_right ht]; omega
  · unfold elementary
    rw [mul_neg]
    rcases he with e | e <;> simp [e]

structure Pulse (P : ZMod m → ℤ) (d : ZMod m) : Prop where
  up : ∀ i j, 0 < P i → 0 < P j → i=j
  down : ∀ i j, P i < 0 → P j < 0 → i=j
  distance : ∀ i j, 0 < P i → P j < 0 → i+d=j ∨ j+d=i

omit [NeZero m] in
lemma Pulse.neg {P : ZMod m → ℤ} (h : Pulse P v) : Pulse (fun i => -P i) v := by
  refine ⟨fun i j hi hj => h.down _ _ (neg_pos.mp hi) (neg_pos.mp hj),
    fun i j hi hj => h.up _ _ (neg_neg_iff_pos.mp hi) (neg_neg_iff_pos.mp hj),?_⟩
  intro i j hi hj
  exact (h.distance j i (neg_neg_iff_pos.mp hj) (neg_pos.mp hi)).symm

omit [NeZero m] in
lemma Pulse.translate {P : ZMod m → ℤ} (h : Pulse P v) (x : ZMod m) :
    Pulse (fun i => P (i+x)) v := by
  refine ⟨fun _ _ hi hj => add_right_cancel (h.up _ _ hi hj),
    fun _ _ hi hj => add_right_cancel (h.down _ _ hi hj),?_⟩
  intro i j hi hj
  rcases h.distance (i+x) (j+x) hi hj with e|e
  · exact .inl (add_right_cancel ((add_right_comm i v x).trans e))
  · exact .inr (add_right_cancel ((add_right_comm j v x).trans e))

lemma mix_unit (hm : 2 ≤ m) (h : a*u=1) (r v : ZMod m) :
    Pulse (mix (row a r) u v) v := by
  let : Fact (1 < m) := ⟨hm⟩
  let hit (i : ZMod m) : Prop := (a*i+r).val+1 = m
  have unique (i j : ZMod m) (hi : hit i) (hj : hit j) : i=j := by
    have he : a*i+r = a*j+r := ZMod.val_injective _ (by unfold hit at *; omega)
    have hh := add_right_cancel he
    calc
      i = (a*u)*i := by rw [h,one_mul]
      _ = (a*i)*u := by ring
      _ = (a*j)*u := by rw [hh]
      _ = (a*u)*j := by ring
      _ = j := by rw [h,one_mul]
  have step (i : ZMod m) :
      row a r (i+u) - row a r i = if (a*i+r).val+1=m then 1-(m:ℤ) else 1 := by
    unfold row
    rw [show a*(i+u)+r = a*i+r+1 by rw [mul_add,h]; ring]
    have hv := ZMod.val_lt (a*i+r)
    have he := ZMod.val_one m
    split
    · rw [ZMod.val_add_of_le (by omega)]
      omega
    · rw [ZMod.val_add_of_lt (by omega)]
      omega
  have pos (i : ZMod m) (hp : 0 < mix (row a r) u v i) : hit i := by
    rw [mix,step,step] at hp
    unfold hit
    split_ifs at hp <;> omega
  have neg (i : ZMod m) (hp : mix (row a r) u v i < 0) : hit (i+v) := by
    rw [mix,step,step] at hp
    unfold hit
    split_ifs at hp <;> omega
  exact ⟨fun i j hi hj => unique i j (pos i hi) (pos j hj),
    fun i j hi hj => add_right_cancel (unique _ _ (neg i hi) (neg j hj)),
    fun i j hi hj => .inr (unique _ _ (neg j hj) (pos i hi))⟩

lemma pulse (hm : 2 ≤ m) (h : elementary a u) (r v : ZMod m) :
    Pulse (mix (row a r) u v) v := by
  rcases h with h|h|h
  · have e (i : ZMod m) : row a r (i+u) = row a r i := by simp [row,mul_add,h]
    have he (i) : mix (row a r) u v i = 0 := by simp [mix,e]
    constructor <;> intro i j <;> simp [he]
  · exact mix_unit hm h r v
  · have e : a * -u = 1 := by rw [mul_neg,h,neg_neg]
    have hh := ((mix_unit hm e r v).translate u).neg
    have id : (fun i => -mix (row a r) (-u) v (i+u)) = mix (row a r) u v := by
      funext i
      simp only [mix,add_right_comm i u v, add_neg_cancel_right]
      ring
    rwa [id] at hh

/- At most two positive sites are available. If there are two, each
must match one negative site at its prescribed cyclic distance. -/
variable {P Q : ZMod m → ℤ}

omit [NeZero m] in
lemma pair_up (hp : Pulse P u) (hq : Pulse Q v) {i j : ZMod m} (hij : i ≠ j)
    (hi : 0 < P i + Q i) (hj : 0 < P j + Q j) :
    (0 < P i ∧ 0 < Q j) ∨ (0 < P j ∧ 0 < Q i) := by
  have ep : ¬(0 < P i ∧ 0 < P j) := fun e => hij (hp.up _ _ e.1 e.2)
  have eq : ¬(0 < Q i ∧ 0 < Q j) := fun e => hij (hq.up _ _ e.1 e.2)
  omega

omit [NeZero m] in
lemma pair_down (hp : Pulse P u) (hq : Pulse Q v) {i j : ZMod m} (hij : i ≠ j)
    (hi : P i + Q i < 0) (hj : P j + Q j < 0) :
    (P i < 0 ∧ Q j < 0) ∨ (P j < 0 ∧ Q i < 0) := by
  have ep : ¬(P i < 0 ∧ P j < 0) := fun e => hij (hp.down _ _ e.1 e.2)
  have eq : ¬(Q i < 0 ∧ Q j < 0) := fun e => hij (hq.down _ _ e.1 e.2)
  omega

def Link (m i j d : ℕ) : Prop :=
  i+d=j ∨ i+d=j+m ∨ j+d=i ∨ j+d=i+m

lemma link {i j : ZMod m} (h : i+u=j ∨ j+u=i) :
    Link m i.val j.val u.val := by
  unfold Link
  rcases h with e|e
  · by_cases hh : i.val+u.val < m
    · left; rw [← ZMod.val_add_of_lt hh,e]
    · have := ZMod.val_add_of_le (not_lt.mp hh)
      rw [e] at this
      omega
  · by_cases hh : j.val+u.val < m
    · exact .inr (.inr (.inl (by rw [← ZMod.val_add_of_lt hh,e])))
    · have := ZMod.val_add_of_le (not_lt.mp hh)
      rw [e] at this
      omega

lemma positions (hm : 8 ≤ m) (hu : 2 ≤ u.val) (hv : 2*v.val ≤ m) (he : u.val ≤ v.val)
    (hp : Pulse P u) (hq : Pulse Q v)
    (hplus : ∀ i, m ≤ (i : ZMod m).val + u.val → 0 < P i + Q i)
    (hminus : ∀ i, (i : ZMod m).val+v.val < m → m ≤ i.val+u.val+v.val → P i + Q i < 0) :
    u.val=2 ∧ v.val=2 := by
  let i : ZMod m := ↑(m-1)
  let j : ZMod m := ↑(m-2)
  have hi : i.val = m-1 := ZMod.val_natCast_of_lt (by omega)
  have hj : j.val = m-2 := ZMod.val_natCast_of_lt (by omega)
  have hij : i ≠ j := fun e => by rw [e] at hi; omega
  have hpos := pair_up hp hq hij (hplus i (by omega)) (hplus j (by omega))
  have hl : u.val=2 := by
    by_contra h
    let k : ZMod m := ↑(m-3)
    have hk : k.val=m-3 := ZMod.val_natCast_of_lt (by omega)
    have hik : i ≠ k := fun e => by rw [e] at hi; omega
    have hjk : j ≠ k := fun e => by rw [e] at hj; omega
    have hk' := hplus k (by omega)
    rcases hpos with ⟨p,q⟩|⟨p,q⟩
    · have h1 : ¬ 0 < P k := fun h => hik (hp.up _ _ p h)
      have h2 : ¬ 0 < Q k := fun h => hjk (hq.up _ _ q h)
      omega
    · have h1 : ¬ 0 < P k := fun h => hjk (hp.up _ _ p h)
      have h2 : ¬ 0 < Q k := fun h => hik (hq.up _ _ q h)
      omega
  let x : ZMod m := ↑(m-1-v.val)
  let y : ZMod m := ↑(m-2-v.val)
  have hx : x.val = m-1-v.val := ZMod.val_natCast_of_lt (by omega)
  have hy : y.val = m-2-v.val := ZMod.val_natCast_of_lt (by omega)
  have hxy : x ≠ y := fun e => by rw [e] at hx; omega
  have hneg := pair_down hp hq hxy (hminus x (by omega) (by omega))
    (hminus y (by omega) (by omega))
  rcases hpos with ⟨p,q⟩|⟨p,q⟩ <;> rcases hneg with ⟨r,s⟩|⟨r,s⟩ <;>
    have h1 := link (hp.distance _ _ p r) <;>
    have h2 := link (hq.distance _ _ q s) <;>
    unfold Link at h1 h2 <;> omega

lemma rise {i : ZMod m} (he : u.val ≤ v.val) (hv : 2*v.val ≤ m)
    (h : m ≤ i.val + u.val) : 0 < mix (row 1 0) u v i := by
  have ht := ZMod.val_lt i
  have h1 := ZMod.val_add_of_le h
  have h2 := ZMod.val_add_of_le (show m ≤ i.val + v.val by omega)
  have h3 := ZMod.val_add_of_lt (show (i+v).val + u.val < m by omega)
  simp only [mix,row,one_mul,add_zero]
  omega

lemma fall {i : ZMod m} (he : u.val ≤ v.val)
    (hl : i.val + v.val < m) (hr : m ≤ i.val + u.val + v.val) :
    mix (row 1 0) u v i < 0 := by
  have h1 := ZMod.val_add_of_lt hl
  have h2 := ZMod.val_add_of_lt (show i.val + u.val < m by omega)
  have h3 := ZMod.val_add_of_le (show m ≤ (i+v).val + u.val by omega)
  simp only [mix,row,one_mul,add_zero]
  omega

lemma force_two (hm : 8 ≤ m) (hu : 2 ≤ u.val) (hv : 2*v.val ≤ m) (he : u.val ≤ v.val)
    (hp : Pulse P u) (hq : Pulse Q v)
    (id : ∀ i, P i+Q i=mix (row 1 0) u v i) : u.val=2 ∧ v.val=2 := by
  apply positions hm hu hv he hp hq
  · intro i hi; rw [id]; exact rise he hv hi
  · intro i hi hj; rw [id]; exact fall he hi hj

lemma two (hm : 8 ≤ m) (hc : Close a r 1 0)
    (hu : 2 ≤ u.val) (hu' : 2*u.val ≤ m) (hv : 2 ≤ v.val) (hv' : 2*v.val ≤ m)
    (ha : elementary a u) (hb : elementary (a-1) v) :
    u.val=2 ∧ v.val=2 := by
  obtain ⟨s,t,eqn⟩ := close_sub hc
  let P := fun i => -mix (row (a-1) s) v u i
  let Q := mix (row a r) u v
  have hp : Pulse P u := (pulse (by omega) hb s u).neg
  have hq : Pulse Q v := pulse (by omega) ha r v
  have id (i) : P i + Q i = mix (row 1 0) u v i := by
    unfold P Q
    rw [mix_swap (row (a-1) s) v u]
    unfold mix
    linarith only [eqn (i+v+u),eqn (i+u),eqn (i+v),eqn i]
  rcases le_total u.val v.val with e|e
  · exact force_two hm hu hv' e hp hq id
  · exact (force_two hm hv hu' e hq hp (fun i => by rw [add_comm,id,mix_swap])).symm

omit [NeZero m] in
lemma ne_small (hm : 8 ≤ m) {d : ℕ} (hd : 0 < d) (he : d ≤ 7) :
    (d : ZMod m) ≠ 0 := by
  intro e
  have hv := ZMod.val_natCast_of_lt (by omega : d < m)
  rw [e,ZMod.val_zero] at hv
  omega

lemma classify (hm : 8 ≤ m) (hc : Close a r 1 0) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    a = -1 ∨ a = 2 ∨ 2*a = 1 := by
  obtain ⟨u,hup,hu,ha⟩ := direction (by omega) a
  obtain ⟨v,hvp,hv,hb⟩ := direction (by omega) (a-1)
  by_cases he : u.val=1
  · have e : u=1 := by simpa [he] using (ZMod.natCast_zmod_val u).symm
    rw [elementary,e,mul_one] at ha
    exact .inl ((ha.resolve_left h0).resolve_left h1)
  by_cases he' : v.val=1
  · have e : v=1 := by simpa [he'] using (ZMod.natCast_zmod_val v).symm
    rw [elementary,e,mul_one] at hb
    rcases hb with e|e|e
    · exact (h1 (sub_eq_zero.mp e)).elim
    · exact .inr (.inl (by linear_combination e))
    · exact (h0 (by linear_combination e)).elim
  obtain ⟨h2,h3⟩ := two hm hc (by omega) hu (by omega) hv ha hb
  have u2 : u = 2 := by simpa [h2] using (ZMod.natCast_zmod_val u).symm
  have v2 : v = 2 := by simpa [h3] using (ZMod.natCast_zmod_val v).symm
  rw [elementary,u2] at ha
  rw [elementary,v2] at hb
  have hn : (1:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=1) (by decide) (by decide)
  have hn2 : (2:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=2) (by decide) (by decide)
  have hn3 : (3:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=3) (by decide) (by decide)
  have hn4 : (4:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=4) (by decide) (by decide)
  right; right
  rcases ha with p|p|p
  · rcases hb with q|q|q
    · exact (hn2 (by linear_combination p-q)).elim
    · exact (hn3 (by linear_combination p-q)).elim
    · exact (hn (by linear_combination p-q)).elim
  · rw [mul_comm,p]
  · rcases hb with q|q|q
    · exact (hn3 (by linear_combination p-q)).elim
    · exact (hn4 (by linear_combination p-q)).elim
    · exact (hn2 (by linear_combination p-q)).elim

/- Consecutive unions must pass *all* tests, not only the one for
the anchors 0 and 1. Change the reference pair. -/

def permitted (b : ZMod m) : Prop := b=0 ∨ b=1 ∨ b = -1 ∨ b = 2 ∨ 2*b=1

variable {S : Finset (ZMod m)} {R : ZMod m → ZMod m}

lemma triple (hm : 8 ≤ m) (h : Packed S R) {i j k z : ZMod m}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (he : (j-i)*z=1) : permitted ((k-i)*z) := by
  obtain ⟨s,c,hs⟩ := close_sub (h k hk i hi)
  obtain ⟨t,d,ht⟩ := close_sub (h j hj i hi)
  have hc : Close (k-i) s (j-i) t := by
    intro x y
    linarith only [h k hk j hj x y,hs x,hs y,ht x,ht y]
  have hw := close_reindex hc z
  rw [he] at hw
  have hh := close_shift hw (-t)
  rw [one_mul, neg_add_cancel] at hh
  by_cases h0 : (k-i)*z=0
  · exact .inl h0
  by_cases h1 : (k-i)*z=1
  · exact .inr (.inl h1)
  exact .inr (.inr (classify hm hh h0 h1))

omit [NeZero m] in
lemma forbidden (hm : 8 ≤ m) :
    ¬permitted (3:ZMod m) ∧ ¬permitted (4:ZMod m) ∧ ¬permitted (-2:ZMod m) := by
  have h1 : (1:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=1) (by decide) (by decide)
  have h2 : (2:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=2) (by decide) (by decide)
  have h3 : (3:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=3) (by decide) (by decide)
  have h4 : (4:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=4) (by decide) (by decide)
  have h5 : (5:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=5) (by decide) (by decide)
  have h7 : (7:ZMod m) ≠ 0 := by simpa using ne_small hm (d:=7) (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · rintro (e|e|e|e|e)
    · exact h3 e
    · exact h2 (by linear_combination e)
    · exact h4 (by linear_combination e)
    · exact h1 (by linear_combination e)
    · exact h5 (by linear_combination e)
  · rintro (e|e|e|e|e)
    · exact h4 e
    · exact h3 (by linear_combination e)
    · exact h5 (by linear_combination e)
    · exact h2 (by linear_combination e)
    · exact h7 (by linear_combination e)
  · rintro (e|e|e|e|e)
    · exact h2 (by linear_combination -e)
    · exact h3 (by linear_combination -e)
    · exact h1 (by linear_combination -e)
    · exact h4 (by linear_combination -e)
    · exact h5 (by linear_combination -e)

lemma extra (hm : 8 ≤ m) (h : Packed S R) (h1 : (1:ZMod m) ∈ S) (hr : R 1 = 0)
    (ha : a ∈ S) (ha0 : a ≠ 0) (ha1 : a ≠ 1) : a = -1 ∨ a = 2 ∨ 2*a = 1 := by
  have hc := h a ha 1 h1
  rw [hr] at hc
  exact classify hm hc ha0 ha1

lemma only_extra (hm : 8 ≤ m) (h : Packed S R) (h0 : (0:ZMod m) ∈ S)
    (h1 : (1:ZMod m) ∈ S) (hr : R 1 = 0)
    (ha : a ∈ S) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hb : b ∈ S) (hb0 : b ≠ 0) (hb1 : b ≠ 1) : a = b := by
  obtain ⟨hn,hf,ht⟩ := forbidden (m:=m) hm
  have e : (-1:ZMod m) ∈ S → (2:ZMod m) ∈ S → False := by
    intro hu hv
    have hs := triple hm h hu h0 hv (z:=1) (by ring)
    rw [show ((2:ZMod m)- -1)*1=3 by ring] at hs
    exact hn hs
  have mid {j : ZMod m} (hj : j ∈ S) (he : 2*j=1) :
      (-1:ZMod m) ∉ S ∧ (2:ZMod m) ∉ S := by
    have hp : (j-0)*2=1 := by rw [sub_zero,mul_comm,he]
    constructor
    · intro ha
      have hs := triple hm h h0 hj ha hp
      rw [show ((-1:ZMod m)-0)*2= -2 by ring] at hs
      exact ht hs
    · intro ha
      have hs := triple hm h h0 hj ha hp
      rw [show ((2:ZMod m)-0)*2=4 by ring] at hs
      exact hf hs
  rcases extra hm h h1 hr ha ha0 ha1 with rfl|rfl|ea <;>
    rcases extra hm h h1 hr hb hb0 hb1 with rfl|rfl|eb
  · rfl
  · exact (e ha hb).elim
  · exact ((mid hb eb).1 ha).elim
  · exact (e hb ha).elim
  · rfl
  · exact ((mid hb eb).2 ha).elim
  · exact ((mid ha ea).1 hb).elim
  · exact ((mid ha ea).2 hb).elim
  · calc
      a = a*(2*b) := by rw [eb,mul_one]
      _ = (2*a)*b := by ring
      _ = b := by rw [ea,one_mul]

/- Small periods. The finite checks are over actual residue representatives. -/

def tint {m : ℕ} (a : ZMod m) : ℕ := if a.val=2 ∨ a.val=6 then 0 else 1

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
lemma four_test :
    ∀ a r : ZMod 4, a ≠ 0 → a ≠ 1 → Close a r 1 0 →
    ∀ b s : ZMod 4, b ≠ 0 → b ≠ 1 → Close b s 1 0 → Close a r b s → a=b := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
lemma six_test :
    ∀ a r : ZMod 6, a ≠ 0 → a ≠ 1 → Close a r 1 0 →
    ∀ b s : ZMod 6, b ≠ 0 → b ≠ 1 → Close b s 1 0 → Close a r b s → a=b := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
lemma seven_test :
    ∀ a r : ZMod 7, a ≠ 0 → a ≠ 1 → Close a r 1 0 →
    ∀ b s : ZMod 7, b ≠ 0 → b ≠ 1 → tint a = tint b →
      Close b s 1 0 → Close a r b s → a=b := by
  decide +kernel

omit [NeZero m] in
lemma by_color (S : Finset (ZMod m)) (k : ℕ) (f : ZMod m → ℕ)
    (hk : ∀ a, f a < k)
    (hinj : ∀ a ∈ S, a ≠ 0 → a ≠ 1 → ∀ b ∈ S, b ≠ 0 → b ≠ 1 → f a=f b → a=b) :
    S.card ≤ 2+k := by
  let g : ZMod m → ℕ := fun a => if a=0 then 0 else if a=1 then 1 else 2+f a
  rw [← card_range (2+k)]
  apply card_le_card_of_injOn g
  · intro a _
    change g a ∈ range (2+k)
    rw [mem_range]
    have := hk a
    unfold g
    split_ifs <;> omega
  · intro a ha b hb e
    change g a = g b at e
    unfold g at e
    split_ifs at e <;> first
      | omega
      | exact Eq.trans (show a=0 by assumption) (show b=0 by assumption).symm
      | exact Eq.trans (show a=1 by assumption) (show b=1 by assumption).symm
      | exact hinj a ha ‹_› ‹_› b hb ‹_› ‹_› (by omega)

omit [NeZero m] in
lemma stock (h : Packed S R) (h1 : (1:ZMod m) ∈ S) (hr : R 1=0)
    {a : ZMod m} (ha : a ∈ S) : Close a (R a) 1 0 := by
  simpa only [hr] using h a ha 1 h1

lemma small (hm : 2 ≤ m) (hu : m < 8) (h : Packed S R)
    (h1 : (1:ZMod m) ∈ S) (hr : R 1=0) : S.card ≤ ceiling m := by
  have hle : S.card ≤ m := by simpa only [ZMod.card] using S.card_le_univ
  interval_cases m
  · exact hle
  · exact hle
  · apply by_color S 1 (fun _ => 0) (by simp)
    intro a ha ha0 ha1 b hb hb0 hb1 _
    exact four_test _ _ ha0 ha1 (stock h h1 hr ha) _ _ hb0 hb1 (stock h h1 hr hb) (h _ ha _ hb)
  · exact hle
  · apply by_color S 1 (fun _ => 0) (by simp)
    intro a ha ha0 ha1 b hb hb0 hb1 _
    exact six_test _ _ ha0 ha1 (stock h h1 hr ha) _ _ hb0 hb1 (stock h h1 hr hb) (h _ ha _ hb)
  · apply by_color S 2 tint (fun _ => by unfold tint; split <;> decide)
    intro a ha ha0 ha1 b hb hb0 hb1 e
    exact seven_test _ _ ha0 ha1 (stock h h1 hr ha) _ _ hb0 hb1 e (stock h h1 hr hb) (h _ ha _ hb)

theorem solution : RampFamilyTarget := by
  intro m _ hm S r h0 h1 hr h
  refine ⟨?_,fun hu _ ha => extra hu h h1 hr ha⟩
  by_cases hu : m < 8
  · exact small hm hu h h1 hr
  rw [show ceiling m = 3 by unfold ceiling; split_ifs <;> omega]
  apply by_color S 1 (fun _ => 0) (by simp)
  intro a ha ha0 ha1 b hb hb0 hb1 _
  exact only_extra (by omega) h h0 h1 hr ha ha0 ha1 hb hb0 hb1

end RampFamily
