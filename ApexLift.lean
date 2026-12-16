module

public import OddAdditive

@[expose] public section
namespace OddAdditive.AL
open Finset

/-! ## FPP definitions -/

section Defs

variable {β : Type*} [DecidableEq β]

/-- Degree of `x` in a multifamily `H`, counted with multiplicity (FPP §3). -/
def deg (H : Multiset (Finset β)) (x : β) : ℕ :=
  Multiset.card (H.filter (fun A => x ∈ A))

/-- FPP Def. 1 / §3: a multifamily of at least two nonempty sets in which every element
has odd degree or degree zero. -/
def IsOddSunflower (H : Multiset (Finset β)) : Prop :=
  2 ≤ Multiset.card H ∧ (∀ A ∈ H, A.Nonempty) ∧ ∀ x : β, deg H x = 0 ∨ Odd (deg H x)

/-- No subfamily `G ⊆ F` (distinct members) is an odd-sunflower. -/
def OddSunflowerFree (F : Finset (Finset β)) : Prop :=
  ∀ G ⊆ F, ¬ IsOddSunflower G.val

/-- Antichain: `A, B ∈ F`, `A ⊆ B` imply `A = B`. -/
def IsAntichainF (F : Finset (Finset β)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

end Defs

/-! ## (G) Generic parity core and apex lemma -/

section Generic

variable {α V : Type*} [DecidableEq α] [AddCommGroup V] [Module (ZMod 2) V]

/-- `O` is an *odd family*: every point of its union lies in an odd number of members. -/
def IsOddFam (O : Finset (Finset α)) : Prop :=
  ∀ p ∈ O.biUnion id, Odd (O.filter (fun B => p ∈ B)).card

instance (O : Finset (Finset α)) : Decidable (IsOddFam O) := by
  unfold IsOddFam; infer_instance

/-- Relaxed closure (R): only odd families of ODD cardinality `≥ 3` are constrained. -/
def CondR (D : Finset (Finset α)) (tau : Finset α → V) : Prop :=
  ∀ O ⊆ D, Odd O.card → 3 ≤ O.card → IsOddFam O →
    O.biUnion id ∈ D ∧ tau (O.biUnion id) = ∑ B ∈ O, tau B

theorem natCast_zmod2 (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  split_ifs with h
  · exact (ZMod.natCast_eq_one_iff_odd).2 h
  · exact (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)

theorem odd_iff_cast (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).symm

/-- Members of odd multiplicity. -/
def oddPart (M : Multiset (Finset α)) : Finset (Finset α) :=
  M.toFinset.filter (fun B => Odd (M.count B))

theorem card_filter_eq_sum_count (M : Multiset (Finset α)) (q : Finset α → Prop)
    [DecidablePred q] :
    Multiset.card (M.filter q) = ∑ A ∈ M.toFinset.filter q, M.count A := by
  rw [← Multiset.toFinset_sum_count_eq (M.filter q), Multiset.toFinset_filter]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Multiset.count_filter, ite_eq_left (Finset.mem_filter.mp hA).2]

theorem countP_cast (M : Multiset (Finset α)) (q : Finset α → Prop) [DecidablePred q] :
    (M.countP q : ZMod 2) = (((oddPart M).filter q).card : ZMod 2) := by
  rw [Multiset.countP_eq_card_filter, card_filter_eq_sum_count, Nat.cast_sum,
    Finset.sum_congr rfl (fun i _ => natCast_zmod2 (M.count i)), sum_boole, oddPart,
    filter_filter, filter_filter]
  simp only [and_comm]

theorem card_cast (M : Multiset (Finset α)) :
    (Multiset.card M : ZMod 2) = ((oddPart M).card : ZMod 2) := by
  have h := countP_cast M (fun _ => True)
  rw [Multiset.countP_true] at h
  rw [h, filter_true_of_mem (fun _ _ => trivial)]

/-- **Parity core (n-independent).**  If (R) holds, then for every multiset `M` of members of
`D` of ODD size in which every point of the union has odd degree, `⋃ M ∈ D` and
`tau (⋃ M) = ∑_{B ∈ M} tau B` (with multiplicity, in `V`). -/
theorem core (D : Finset (Finset α)) (tau : Finset α → V) (hR : CondR D tau)
    (M : Multiset (Finset α)) (hM : ∀ B ∈ M, B ∈ D) (hcard : Odd (Multiset.card M))
    (hodd : ∀ p ∈ M.toFinset.biUnion id, Odd (M.countP (fun B => p ∈ B))) :
    M.toFinset.biUnion id ∈ D ∧ tau (M.toFinset.biUnion id) = (M.map tau).sum := by
  classical
  set O := oddPart M with hO
  have hOD : O ⊆ D := fun B hB => hM B (Multiset.mem_toFinset.1 (mem_filter.1 hB).1)
  have hOcard : Odd O.card := by
    rw [odd_iff_cast, ← card_cast, ← odd_iff_cast]; exact hcard
  have hdeg : ∀ p, Odd (M.countP (fun B => p ∈ B)) ↔ Odd (O.filter (fun B => p ∈ B)).card := by
    intro p; rw [odd_iff_cast, odd_iff_cast, countP_cast]
  have hU : M.toFinset.biUnion id = O.biUnion id := by
    ext p; constructor
    · intro hp
      have h1 := (hdeg p).1 (hodd p hp)
      obtain ⟨B, hB⟩ := card_pos.1 h1.pos
      rw [mem_filter] at hB
      exact mem_biUnion.2 ⟨B, hB.1, hB.2⟩
    · intro hp
      obtain ⟨B, hB, hpB⟩ := mem_biUnion.1 hp
      exact mem_biUnion.2 ⟨B, (mem_filter.1 hB).1, hpB⟩
  have hOodd : IsOddFam O := by
    intro p hp
    exact (hdeg p).1 (hodd p (by rw [hU]; exact hp))
  have hsum : (M.map tau).sum = ∑ B ∈ O, tau B := by
    rw [Finset.sum_multiset_map_count, hO, oddPart, sum_filter]
    refine sum_congr rfl fun B _ => ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), natCast_zmod2]
    split_ifs <;> simp
  rw [hU, hsum]
  by_cases h1 : O.card = 1
  · obtain ⟨A, hA⟩ := card_eq_one.1 h1
    have hAD : A ∈ D := hOD (by rw [hA]; exact mem_singleton_self A)
    rw [hA]; simp [hAD]
  · obtain ⟨k, hk⟩ := hOcard
    exact hR O hOD ⟨k, hk⟩ (by omega) hOodd

variable [Fintype α] {n : ℕ}

/-- `x ∈ K_C`: every block in `D` and the type vector in the code `C`. -/
def InK (D : Finset (Finset α)) (tau : Finset α → V) (C : AddSubgroup (Fin n → V))
    (x : Fin n → Finset α) : Prop :=
  (∀ j, x j ∈ D) ∧ (fun j => tau (x j)) ∈ C

/-- `x ∈ Max(K_C)`: inclusion-maximal (blockwise) in `K_C`. -/
def MaxK (D : Finset (Finset α)) (tau : Finset α → V) (C : AddSubgroup (Fin n → V))
    (x : Fin n → Finset α) : Prop :=
  InK D tau C x ∧ ∀ y, InK D tau C y → (∀ j, x j ⊆ y j) → y = x

/-- The set `{apex} ∪ X` on the ground set `Option (Fin n × α)` (`none` = apex, `some (j,p)` =
point `p` of block `j`). -/
def apexSet (x : Fin n → Finset α) : Finset (Option (Fin n × α)) :=
  insert none ((univ.filter (fun q : Fin n × α => q.2 ∈ x q.1)).map Function.Embedding.some)

theorem none_mem_apexSet (x : Fin n → Finset α) : none ∈ apexSet x := mem_insert_self _ _

theorem some_mem_apexSet (x : Fin n → Finset α) (j : Fin n) (p : α) :
    some (j, p) ∈ apexSet x ↔ p ∈ x j := by
  simp [apexSet]

theorem apexSet_subset_iff (x y : Fin n → Finset α) :
    apexSet x ⊆ apexSet y ↔ ∀ j, x j ⊆ y j := by
  constructor
  · intro h j p hp
    exact (some_mem_apexSet y j p).1 (h ((some_mem_apexSet x j p).2 hp))
  · intro h q hq
    rcases q with _ | ⟨j, p⟩
    · exact none_mem_apexSet y
    · exact (some_mem_apexSet y j p).2 (h j ((some_mem_apexSet x j p).1 hq))

theorem apexSet_injective : Function.Injective (apexSet (α := α) (n := n)) := by
  intro x y h
  funext j
  exact Subset.antisymm ((apexSet_subset_iff x y).1 h.le j) ((apexSet_subset_iff y x).1 h.ge j)

def apexEmb : (Fin n → Finset α) ↪ Finset (Option (Fin n × α)) := ⟨apexSet, apexSet_injective⟩

/-- **Apex lemma, general form.**  For any block `D`, type map `tau` satisfying
(R), any code `C`, and any finite set `FX ⊆ Max(K_C)`, the family `{apex ∪ X : X ∈ FX}` is
odd-sunflower-free and an antichain. -/
theorem apex_free (D : Finset (Finset α)) (tau : Finset α → V) (hR : CondR D tau)
    (C : AddSubgroup (Fin n → V)) (FX : Finset (Fin n → Finset α))
    (hF : ∀ x ∈ FX, MaxK D tau C x) :
    OddSunflowerFree (FX.map apexEmb) ∧ IsAntichainF (FX.map apexEmb) := by
  classical
  constructor
  · intro G hG hS
    obtain ⟨GX, hGX, rfl⟩ := Finset.subset_map_iff.1 hG
    obtain ⟨h2, -, hdeg⟩ := hS
    have h2' : 2 ≤ GX.card := by
      rw [Finset.map_val, Multiset.card_map] at h2; exact h2
    have hdegf : ∀ q, deg (GX.map apexEmb).val q = (GX.filter (fun x => q ∈ apexSet x)).card := by
      intro q
      rw [deg, Finset.map_val, Multiset.filter_map, Multiset.card_map]
      rfl
    have hcardodd : Odd GX.card := by
      have h := hdeg none
      rw [hdegf, filter_true_of_mem (fun x _ => none_mem_apexSet x)] at h
      rcases h with h | h
      · omega
      · exact h
    have hGXmax : ∀ x ∈ GX, MaxK D tau C x := fun x hx => hF x (hGX hx)
    set U : Fin n → Finset α := fun j => (GX.val.map (fun x => x j)).toFinset.biUnion id
      with hUdef
    have hmemU : ∀ j p, p ∈ U j ↔ ∃ x ∈ GX, p ∈ x j := by
      intro j p; simp [hUdef]
    have hblock : ∀ j, U j ∈ D ∧ tau (U j) = ∑ x ∈ GX, tau (x j) := by
      intro j
      have hM : ∀ B ∈ GX.val.map (fun x => x j), B ∈ D := by
        intro B hB
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hB
        exact (hGXmax x hx).1.1 j
      have hcnt : ∀ p, (GX.val.map (fun x => x j)).countP (fun B => p ∈ B) =
          (GX.filter (fun x => p ∈ x j)).card := by
        intro p; rw [Multiset.countP_map]; rfl
      have hc : Odd (Multiset.card (GX.val.map (fun x => x j))) := by
        rw [Multiset.card_map]; exact hcardodd
      have h := core D tau hR _ hM hc (fun p hp => by
        rw [hcnt]
        have hd := hdeg (some (j, p))
        rw [hdegf] at hd
        simp only [some_mem_apexSet] at hd
        rcases hd with hd | hd
        · exfalso
          obtain ⟨x, hx, hpx⟩ := (hmemU j p).1 hp
          rw [card_eq_zero, filter_eq_empty_iff] at hd
          exact hd hx hpx
        · exact hd)
      refine ⟨h.1, ?_⟩
      rw [h.2, Multiset.map_map]; rfl
    have hUK : InK D tau C U := by
      refine ⟨fun j => (hblock j).1, ?_⟩
      have : (fun j => tau (U j)) = ∑ x ∈ GX, (fun j => tau (x j)) := by
        funext j; rw [(hblock j).2, Finset.sum_apply]
      rw [this]
      exact AddSubgroup.sum_mem C (fun x hx => (hGXmax x hx).1.2)
    have hall : ∀ x ∈ GX, U = x := fun x hx =>
      (hGXmax x hx).2 U hUK (fun j p hp => (hmemU j p).2 ⟨x, hx, hp⟩)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2'
    exact hab ((hall a ha).symm.trans (hall b hb))
  · intro A hA B hB hAB
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hA
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hB
    have hxy : ∀ j, x j ⊆ y j := (apexSet_subset_iff x y).1 hAB
    rw [(hF x hx).2 y (hF y hy).1 hxy]

end Generic

/-- Pass from the counting theorem's disjoint-union representation to the apex family. -/
theorem lift {n : ℕ} (D : Finset (Finset (Fin 4))) (tau : Finset (Fin 4) → Fin 3 → ZMod 2)
    (h : CondR D tau) (C : Submodule (ZMod 2) (Fin n → Fin 3 → ZMod 2))
    (F : Finset (Finset (Fin n × Fin 4)))
    (hf : ∀ A ∈ F, A ∈ MaxKH (fun _ => (↑D : Set (Finset (Fin 4)))) (fun _ => tau) C) :
    ∃ G : Finset (Finset (Option (Fin n × Fin 4))), Defs.OddSunflowerFree G ∧ G.card = F.card := by
  classical
  have hi : Function.Injective (proj : Finset (Fin n × Fin 4) → _) :=
    Function.LeftInverse.injective emb_proj
  refine ⟨(F.image proj).map apexEmb, ?_, by rw [card_map, card_image_of_injective _ hi]⟩
  refine (apex_free D tau h C.toAddSubgroup (F.image proj) ?_).1
  intro x hx
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
  refine ⟨(hf A hA).1, ?_⟩
  intro y hy hs
  have hb : emb y ∈ KH (fun _ => (↑D : Set (Finset (Fin 4)))) (fun _ => tau) C := by
    change (∀ i, proj (emb y) i ∈ D) ∧ (fun i => tau (proj (emb y) i)) ∈ C
    rw [proj_emb]
    exact hy
  have he : emb y = A := (hf A hA).2.2 _ hb (by
    intro p hp
    exact mem_emb.mpr (hs p.1 (mem_proj.mpr hp)))
  exact (proj_emb y).symm.trans (congrArg proj he)

#print axioms lift
end OddAdditive.AL
