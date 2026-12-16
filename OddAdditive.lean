module

public import Mathlib

@[expose] public section

open Finset

namespace OddAdditive

section Product

variable {α V : Type*} [DecidableEq α] [Fintype α] [AddCommGroup V] [Module (ZMod 2) V]
variable {n : ℕ}

/-- Projection of a subset of the disjoint union `Fin n × α` onto block `i`. -/
def proj (A : Finset (Fin n × α)) (i : Fin n) : Finset α := univ.filter (fun a => (i, a) ∈ A)

/-- Embedding of a tuple of block-subsets into the disjoint union. -/
def emb (X : Fin n → Finset α) : Finset (Fin n × α) := univ.filter (fun p => p.2 ∈ X p.1)

@[simp] lemma mem_proj {A : Finset (Fin n × α)} {i : Fin n} {a : α} :
    a ∈ proj A i ↔ (i, a) ∈ A := by simp [proj]

@[simp] lemma mem_emb {X : Fin n → Finset α} {p : Fin n × α} : p ∈ emb X ↔ p.2 ∈ X p.1 := by
  simp [emb]

lemma proj_emb (X : Fin n → Finset α) : proj (emb X) = X := by
  funext i; ext a; simp

lemma emb_proj (A : Finset (Fin n × α)) : emb (proj A) = A := by
  ext p; simp

/-- Heterogeneous product: block `i` carries its own family `D i` and type map `tau i`
(blocks with fewer points are hosted inside the common block type `α`).
`KH = {X : ∀ i, X i ∈ D i, (tau i (X i))_i ∈ C'}`, encoded on subsets of `Fin n × α`. -/
def KH (D : Fin n → Set (Finset α)) (tau : Fin n → Finset α → V)
    (C' : Submodule (ZMod 2) (Fin n → V)) : Set (Finset (Fin n × α)) :=
  {A | (∀ i, proj A i ∈ D i) ∧ (fun i => tau i (proj A i)) ∈ C'}

/-- Inclusion-maximal nonempty members of `KH`. -/
def MaxKH (D : Fin n → Set (Finset α)) (tau : Fin n → Finset α → V)
    (C' : Submodule (ZMod 2) (Fin n → V)) : Set (Finset (Fin n × α)) :=
  {A | A ∈ KH D tau C' ∧ A.Nonempty ∧ ∀ B ∈ KH D tau C', A ⊆ B → B = A}

section Hetero

variable {D : Fin n → Set (Finset α)} {tau : Fin n → Finset α → V}
  {C' : Submodule (ZMod 2) (Fin n → V)}

/-- `Δ(X) = {tau Y - tau X : Y ∈ D, X ⊊ Y}` for a single block. -/
def Delta (D : Set (Finset α)) (tau : Finset α → V) (X : Finset α) : Set V :=
  {v | ∃ Y ∈ D, X ⊂ Y ∧ v = tau Y - tau X}

/-- **Deterministic core of the first-moment step.**  Let `A ∈ KH` be nonempty with every
projection admissible (`0 ∉ Δ_i`), and let `W = ⊕_i span Δ_i(proj A i)`.  If the outer code meets
`W` only in `0` (for `C' = ker H`: `H` is injective on `W`), then `A` is a maximal member. -/
theorem mem_maxKH_of_disjoint {A : Finset (Fin n × α)} (hA : A ∈ KH D tau C') (hne : A.Nonempty)
    (hadm : ∀ i, (0 : V) ∉ Delta (D i) (tau i) (proj A i))
    (hdisj : ∀ w ∈ C',
      (∀ i, w i ∈ Submodule.span (ZMod 2) (Delta (D i) (tau i) (proj A i))) → w = 0) :
    A ∈ MaxKH D tau C' := by
  refine ⟨hA, hne, fun B hB hAB => ?_⟩
  let w : Fin n → V := fun i => tau i (proj B i) - tau i (proj A i)
  have hwC : w ∈ C' := C'.sub_mem hB.2 hA.2
  have hsub : ∀ i, proj A i ⊆ proj B i := fun i a ha => mem_proj.2 (hAB (mem_proj.1 ha))
  have hmemD : ∀ i, proj B i ≠ proj A i → w i ∈ Delta (D i) (tau i) (proj A i) :=
    fun i h => ⟨proj B i, hB.1 i, Finset.ssubset_iff_subset_ne.2 ⟨hsub i, Ne.symm h⟩, rfl⟩
  have hwW : ∀ i, w i ∈ Submodule.span (ZMod 2) (Delta (D i) (tau i) (proj A i)) := by
    intro i
    by_cases h : proj B i = proj A i
    · have h0 : w i = 0 := by simp only [w, h, sub_self]
      rw [h0]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (hmemD i h)
  have hw0 := hdisj w hwC hwW
  have hpi : ∀ i, proj B i = proj A i := by
    intro i
    by_contra h
    have h1 := hmemD i h
    have h2 : w i = 0 := by rw [hw0]; rfl
    rw [h2] at h1
    exact hadm i h1
  rw [← emb_proj B, ← emb_proj A]
  congr 1
  funext i
  exact hpi i

end Hetero

end Product

section FirstMoment

variable {n b : ℕ}

/-- Ambient space of type vectors: `n` blocks of `b` bits. -/
abbrev E (n b : ℕ) := Fin n → Fin b → ZMod 2

/-- Dot product on `E n b`. -/
def dot (h v : E n b) : ZMod 2 := ∑ i, ∑ k, h i k * v i k

lemma dot_add_left (h h' v : E n b) : dot (h + h') v = dot h v + dot h' v := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (h v v' : E n b) : dot h (v + v') = dot h v + dot h v' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_zero_right (h : E n b) : dot h 0 = 0 := by simp [dot]

lemma dot_smul_right (h v : E n b) (c : ZMod 2) : dot h (c • v) = c * dot h v := by
  simp [dot, Finset.mul_sum, mul_left_comm]

/-- Unit vector. -/
def ev (i : Fin n) (k : Fin b) : E n b := Pi.single i (Pi.single k 1)

lemma dot_ev (i : Fin n) (k : Fin b) (v : E n b) : dot (ev i k) v = v i k := by
  unfold dot ev
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

lemma zmod2_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert x h; decide

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

lemma E_add_add_self (h e : E n b) : h + e + e = h := by
  funext i k
  simp only [Pi.add_apply]
  rw [add_assoc, zmod2_add_self, add_zero]

lemma exists_dot_one {u : E n b} (hu : u ≠ 0) : ∃ e, dot e u = 1 := by
  by_contra hne
  push Not at hne
  apply hu
  funext i k
  have := hne (ev i k)
  rw [dot_ev] at this
  by_contra h0
  exact this (zmod2_ne_zero h0)

lemma exists_dot_sep {u v : E n b} (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ e, dot e u = 0 ∧ dot e v = 1 := by
  by_cases h : ∃ i k, v i k = 1 ∧ u i k = 0
  · obtain ⟨i, k, h1, h2⟩ := h
    exact ⟨ev i k, by rw [dot_ev, h2], by rw [dot_ev, h1]⟩
  · push Not at h
    -- every 1 of v is a 1 of u
    have h' : ∀ i k, v i k = 1 → u i k = 1 := by
      intro i k hvk
      have := h i k hvk
      exact zmod2_ne_zero this
    obtain ⟨i, k, hik⟩ : ∃ i k, u i k ≠ v i k := by
      by_contra hc
      push Not at hc
      exact huv (funext fun i => funext fun k => hc i k)
    have hv0 : v i k = 0 := by
      by_contra h0
      exact hik (by rw [h' i k (zmod2_ne_zero h0), zmod2_ne_zero h0])
    have hu1 : u i k = 1 := by
      by_contra h1
      have : u i k = 0 := by
        by_contra h0; exact h1 (zmod2_ne_zero h0)
      exact hik (by rw [this, hv0])
    obtain ⟨i', k', hv1⟩ : ∃ i' k', v i' k' = 1 := by
      by_contra hc
      push Not at hc
      exact hv (funext fun i => funext fun k => by
        by_contra h0; exact hc i k (zmod2_ne_zero h0))
    have hu1' := h' i' k' hv1
    refine ⟨ev i k + ev i' k', ?_, ?_⟩
    · rw [dot_add_left, dot_ev, dot_ev, hu1, hu1']; decide
    · rw [dot_add_left, dot_ev, dot_ev, hv0, hv1]; decide

/-- Translation-involution splitting. -/
lemma card_split (s : Finset (E n b)) (P : E n b → Prop) [DecidablePred P] (e : E n b)
    (hs : ∀ h ∈ s, h + e ∈ s) (hP : ∀ h ∈ s, (P (h + e) ↔ ¬ P h)) :
    (s.filter P).card * 2 = s.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) P
  have h2 : (s.filter (fun h => ¬ P h)).card = (s.filter P).card := by
    refine Finset.card_nbij' (fun h => h + e) (fun h => h + e) ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
      refine ⟨hs h hh.1, ?_⟩
      rw [hP h hh.1]; exact hh.2
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
      refine ⟨hs h hh.1, ?_⟩
      rw [hP h hh.1]; exact not_not.2 hh.2
    · intro h _; exact E_add_add_self h e
    · intro h _; exact E_add_add_self h e
  omega

lemma zmod2_add_one_eq_zero_iff (x : ZMod 2) : x + 1 = 0 ↔ ¬ x = 0 := by revert x; decide

lemma card_dot_zero {u : E n b} (hu : u ≠ 0) :
    ((univ : Finset (E n b)).filter (fun h => dot h u = 0)).card * 2 = Fintype.card (E n b) := by
  obtain ⟨e, he⟩ := exists_dot_one hu
  rw [← Finset.card_univ]
  refine card_split _ _ e (fun h _ => mem_univ _) (fun h _ => ?_)
  rw [dot_add_left, he, zmod2_add_one_eq_zero_iff]

lemma card_dot_zero_zero {u v : E n b} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ((univ : Finset (E n b)).filter (fun h => dot h u = 0 ∧ dot h v = 0)).card * 4 =
      Fintype.card (E n b) := by
  obtain ⟨e, he1, he2⟩ := exists_dot_sep hv huv
  have hsplit := card_split ((univ : Finset (E n b)).filter (fun h => dot h u = 0))
    (fun h => dot h v = 0) e
    (fun h hh => by
      rw [mem_filter] at hh ⊢
      exact ⟨mem_univ _, by rw [dot_add_left, hh.2, he1, add_zero]⟩)
    (fun h _ => by rw [dot_add_left, he2, zmod2_add_one_eq_zero_iff])
  rw [Finset.filter_filter] at hsplit
  have h1 := card_dot_zero hu
  omega

/-- Counting conditions on all rows of a random matrix. -/
lemma card_rows {R : ℕ} (P : E n b → Prop) [DecidablePred P] :
    ((univ : Finset (Fin R → E n b)).filter (fun H => ∀ j, P (H j))).card =
      ((univ : Finset (E n b)).filter P).card ^ R := by
  have : (univ : Finset (Fin R → E n b)).filter (fun H => ∀ j, P (H j)) =
      Fintype.piFinset (fun _ => (univ : Finset (E n b)).filter P) := by
    ext H; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Union-bound first-moment count.**  For `t ∉ W`, `|W| ≤ 2^r` and `r + 1` random rows,
at least a `2^-(r+2)` fraction of all matrices `H` satisfy `H t = 0` and `H w ≠ 0` for every
nonzero `w ∈ W`. -/
theorem card_good (t : E n b) (W : Finset (E n b)) (r : ℕ) (ht : t ∉ W) (h0 : (0 : E n b) ∈ W)
    (hW : W.card ≤ 2 ^ r) :
    Fintype.card (Fin (r + 1) → E n b) ≤
      ((univ : Finset (Fin (r + 1) → E n b)).filter (fun H =>
        (∀ j, dot (H j) t = 0) ∧ ∀ w ∈ W, w ≠ 0 → ¬ ∀ j, dot (H j) w = 0)).card * 2 ^ (r + 2) := by
  classical
  have ht0 : t ≠ 0 := fun h => ht (h ▸ h0)
  set cE := Fintype.card (E n b) with hcE
  set c := ((univ : Finset (E n b)).filter (fun h => dot h t = 0)).card with hc
  have hc2 : c * 2 = cE := card_dot_zero ht0
  have hpair4 : ∀ w ∈ W, w ≠ 0 →
      ((univ : Finset (E n b)).filter (fun h => dot h t = 0 ∧ dot h w = 0)).card * 4 = cE :=
    fun w hw hw0 => card_dot_zero_zero ht0 hw0 (fun h => ht (h ▸ hw))
  set T0 := (univ : Finset (Fin (r + 1) → E n b)).filter (fun H => ∀ j, dot (H j) t = 0)
  set Good := (univ : Finset (Fin (r + 1) → E n b)).filter (fun H =>
        (∀ j, dot (H j) t = 0) ∧ ∀ w ∈ W, w ≠ 0 → ¬ ∀ j, dot (H j) w = 0)
  have hT0 : T0.card = c ^ (r + 1) := card_rows (fun h => dot h t = 0)
  have hsub : T0 \ Good ⊆ (W.filter (· ≠ 0)).biUnion (fun w =>
      (univ : Finset (Fin (r + 1) → E n b)).filter
        (fun H => ∀ j, dot (H j) t = 0 ∧ dot (H j) w = 0)) := by
    intro H hH
    rw [mem_sdiff] at hH
    obtain ⟨hT, hG⟩ := hH
    rw [mem_filter] at hT
    have : ¬ ∀ w ∈ W, w ≠ 0 → ¬ ∀ j, dot (H j) w = 0 :=
      fun h => hG (mem_filter.2 ⟨mem_univ _, hT.2, h⟩)
    push Not at this
    obtain ⟨w, hw, hw0, hj⟩ := this
    rw [mem_biUnion]
    exact ⟨w, mem_filter.2 ⟨hw, hw0⟩, mem_filter.2 ⟨mem_univ _, fun j => ⟨hT.2 j, hj j⟩⟩⟩
  have hbad : (T0 \ Good).card * 4 ^ (r + 1) ≤ 2 ^ r * cE ^ (r + 1) := by
    calc (T0 \ Good).card * 4 ^ (r + 1)
        ≤ (∑ w ∈ W.filter (· ≠ 0), ((univ : Finset (Fin (r + 1) → E n b)).filter
            (fun H => ∀ j, dot (H j) t = 0 ∧ dot (H j) w = 0)).card) * 4 ^ (r + 1) :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ w ∈ W.filter (· ≠ 0), cE ^ (r + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun w hw => ?_)
          rw [mem_filter] at hw
          rw [card_rows (fun h => dot h t = 0 ∧ dot h w = 0), ← mul_pow, hpair4 w hw.1 hw.2]
      _ = (W.filter (· ≠ 0)).card * cE ^ (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ r * cE ^ (r + 1) :=
          Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hW)
  have hGsub : Good ⊆ T0 := by
    intro H hH
    rw [mem_filter] at hH ⊢
    exact ⟨hH.1, hH.2.1⟩
  have hcard := card_sdiff_add_card_eq_card hGsub
  have hT4 : T0.card * 4 ^ (r + 1) = 2 * (2 ^ r * cE ^ (r + 1)) := by
    rw [hT0, ← mul_pow, show c * 4 = 2 * cE by omega, mul_pow, pow_succ]; ring
  have hG4 : 2 ^ r * cE ^ (r + 1) ≤ Good.card * 4 ^ (r + 1) := by
    have e1 : (T0 \ Good).card * 4 ^ (r + 1) + Good.card * 4 ^ (r + 1) =
        T0.card * 4 ^ (r + 1) := by rw [← add_mul, hcard]
    omega
  rw [Fintype.card_fun, Fintype.card_fin, ← hcE]
  have h44 : Good.card * 4 ^ (r + 1) = 2 ^ r * (Good.card * 2 ^ (r + 2)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  rw [h44] at hG4
  exact Nat.le_of_mul_le_mul_left hG4 (by positivity)


/-- The code `ker H` of a parity-check matrix with rows `H j`. -/
def codeOf {R : ℕ} (H : Fin R → E n b) : Submodule (ZMod 2) (E n b) where
  carrier := {v | ∀ j, dot (H j) v = 0}
  add_mem' := by
    intro v w hv hw j
    rw [dot_add_right, hv j, hw j, add_zero]
  zero_mem' := fun j => dot_zero_right _
  smul_mem' := by
    intro c v hv j
    rw [dot_smul_right, hv j, mul_zero]

lemma mem_codeOf {R : ℕ} (H : Fin R → E n b) (v : E n b) :
    v ∈ codeOf H ↔ ∀ j, dot (H j) v = 0 := Iff.rfl

variable {α : Type*} [DecidableEq α] [Fintype α]

open scoped Classical in
/-- **First moment, existence form.**  Let `G` be a finite set of candidate members such that each
`A ∈ G` comes with a set `W ∋ 0`, `|W| ≤ 2^r`, not containing the type vector of `A`, and such that
`A` is a maximal member for every code `ker H` that contains its type vector and meets `W` only
in `0`.  Then some `(r+1)`-row code keeps at least `|G| / 2^(r+2)` members of `G` maximal. -/
theorem exists_code_many_max {D : Fin n → Set (Finset α)}
    {tau : Fin n → Finset α → (Fin b → ZMod 2)}
    (G : Finset (Finset (Fin n × α))) (r : ℕ)
    (hG : ∀ A ∈ G, ∃ W : Finset (E n b), (fun i => tau i (proj A i)) ∉ W ∧ (0 : E n b) ∈ W ∧
      W.card ≤ 2 ^ r ∧ ∀ H : Fin (r + 1) → E n b, (fun i => tau i (proj A i)) ∈ codeOf H →
        (∀ w ∈ W, w ≠ 0 → w ∉ codeOf H) → A ∈ MaxKH D tau (codeOf H)) :
    ∃ H : Fin (r + 1) → E n b,
      G.card ≤ (G.filter (fun A => A ∈ MaxKH D tau (codeOf H))).card * 2 ^ (r + 2) := by
  by_contra hcon
  push Not at hcon
  set N := Fintype.card (Fin (r + 1) → E n b)
  have hA : ∀ A ∈ G, N ≤ ((univ : Finset (Fin (r + 1) → E n b)).filter
      (fun H => A ∈ MaxKH D tau (codeOf H))).card * 2 ^ (r + 2) := by
    intro A hAG
    obtain ⟨W, ht, h0, hW, hcrit⟩ := hG A hAG
    refine (card_good _ W r ht h0 hW).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    intro H hH
    rw [mem_filter] at hH ⊢
    exact ⟨mem_univ _, hcrit H hH.2.1 (fun w hw hw0 hwc => hH.2.2 w hw hw0 hwc)⟩
  have hswap : ∑ H : Fin (r + 1) → E n b, (G.filter (fun A => A ∈ MaxKH D tau (codeOf H))).card =
      ∑ A ∈ G, ((univ : Finset (Fin (r + 1) → E n b)).filter
        (fun H => A ∈ MaxKH D tau (codeOf H))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : G.card * N ≤ (∑ H : Fin (r + 1) → E n b,
      (G.filter (fun A => A ∈ MaxKH D tau (codeOf H))).card) * 2 ^ (r + 2) := by
    rw [hswap, Finset.sum_mul]
    calc G.card * N = ∑ A ∈ G, N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hA
  have hup : (∑ H : Fin (r + 1) → E n b,
      (G.filter (fun A => A ∈ MaxKH D tau (codeOf H))).card) * 2 ^ (r + 2) < N * G.card := by
    rw [Finset.sum_mul]
    calc ∑ H : Fin (r + 1) → E n b,
          (G.filter (fun A => A ∈ MaxKH D tau (codeOf H))).card * 2 ^ (r + 2)
        < ∑ _H : Fin (r + 1) → E n b, G.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun H _ => hcon H)
      _ = N * G.card := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hlt := hlow.trans_lt hup
  rw [mul_comm] at hlt
  exact lt_irrefl _ hlt

end FirstMoment

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

namespace Defs

variable {α : Type*} [DecidableEq α]

/-- Degree of `x` in a multifamily `H`, counted with multiplicity (FPP §3). -/
def deg (H : Multiset (Finset α)) (x : α) : ℕ :=
  Multiset.card (H.filter (fun A => x ∈ A))

/-- FPP Def. 1 / §3: a multifamily of at least two nonempty sets in which every element
(of the ground type) has odd degree or degree zero. -/
def IsOddSunflower (H : Multiset (Finset α)) : Prop :=
  2 ≤ Multiset.card H ∧ (∀ A ∈ H, A.Nonempty) ∧ ∀ x : α, deg H x = 0 ∨ Odd (deg H x)

instance [Fintype α] (H : Multiset (Finset α)) : Decidable (IsOddSunflower H) := by
  unfold IsOddSunflower; infer_instance

/-- A family `F` is odd-sunflower-free if no subfamily `G ⊆ F` is an odd-sunflower. -/
def OddSunflowerFree (F : Finset (Finset α)) : Prop :=
  ∀ G ⊆ F, ¬ IsOddSunflower G.val

instance [Fintype α] (F : Finset (Finset α)) : Decidable (OddSunflowerFree F) :=
  decidable_of_iff (∀ G ∈ F.powerset, ¬ IsOddSunflower G.val) (by
    simp only [Finset.mem_powerset]; rfl)

/-- `f_odd(n)`: maximum size of an odd-sunflower-free family of subsets of `[n]`. -/
def fOdd (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter OddSunflowerFree).sup Finset.card

/-- `μ_odd := limsup f_odd(n)^{1/n}`. -/
noncomputable def muOdd : ℝ :=
  Filter.limsup (fun n : ℕ => ((fOdd n : ℝ) ^ ((1 : ℝ) / n))) Filter.atTop

end Defs

/-- Odd-sunflower freeness is invariant under relabelling the ground set. -/
theorem osf_map {β γ : Type*} [DecidableEq β] [DecidableEq γ] (e : β ≃ γ)
    (F : Finset (Finset β)) (hF : Defs.OddSunflowerFree F) :
    Defs.OddSunflowerFree
      (F.map ⟨fun A => A.map e.toEmbedding, Finset.map_injective _⟩) := by
  set φ : Finset β ↪ Finset γ := ⟨fun A => A.map e.toEmbedding, Finset.map_injective _⟩
  intro G' hG' hodd
  set G := F.filter (fun A => φ A ∈ G')
  have hGmap : G.map φ = G' := by
    ext y
    simp only [mem_map, G, mem_filter]
    constructor
    · rintro ⟨A, ⟨-, hA⟩, rfl⟩; exact hA
    · intro hy
      obtain ⟨A, hA, rfl⟩ := mem_map.1 (hG' hy)
      exact ⟨A, ⟨hA, hy⟩, rfl⟩
  have hdeg : ∀ x, Defs.deg G.val x = Defs.deg G'.val (e x) := by
    intro x
    rw [← hGmap, Finset.map_val]
    unfold Defs.deg
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1
    refine Multiset.filter_congr (fun A _ => ?_)
    simp [φ]
  apply hF G (filter_subset _ _)
  refine ⟨?_, ?_, ?_⟩
  · have := hodd.1
    rw [← hGmap, Finset.map_val, Multiset.card_map] at this
    exact this
  · intro A hA
    have hA' : φ A ∈ G' := (mem_filter.1 hA).2
    have := hodd.2.1 (φ A) hA'
    simpa [φ] using this
  · intro x
    rw [hdeg]
    exact hodd.2.2 (e x)

lemma card_le_fOdd {N : ℕ} {F : Finset (Finset (Fin N))} (hF : Defs.OddSunflowerFree F) :
    F.card ≤ Defs.fOdd N :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)

lemma fOdd_le_two_pow (N : ℕ) : Defs.fOdd N ≤ 2 ^ N := by
  unfold Defs.fOdd
  refine Finset.sup_le (fun F _ => ?_)
  calc F.card ≤ (Finset.univ : Finset (Finset (Fin N))).card := Finset.card_le_univ F
    _ = 2 ^ N := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

lemma fOdd_rpow_le_two (N : ℕ) : ((Defs.fOdd N : ℝ) ^ ((1 : ℝ) / N)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · calc ((Defs.fOdd N : ℝ) ^ ((1 : ℝ) / N)) ≤ ((2 : ℝ) ^ N) ^ ((1 : ℝ) / N) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          exact_mod_cast fOdd_le_two_pow N
      _ = 2 := by rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hN.ne']

end OddAdditive
