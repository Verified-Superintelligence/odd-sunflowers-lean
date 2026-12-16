module

public import ApexCount
public import ApexLift
public import ApexRate

@[expose] public section

/-! Four-point odd-sunflower construction. The common point is encoded by
Option.none. The entire cost of this point is charged once, outside the product. -/
namespace OddAdditive
open Finset

/- Enumerate exactly the subfamilies of the seven allowed patterns. -/
set_option maxHeartbeats 4000000 in
theorem apex_local : AL.CondR AC.D AC.tau := by
  let valid := fun O : Finset (Finset (Fin 4)) =>
    Odd O.card → 3 ≤ O.card → AL.IsOddFam O →
      O.biUnion id ∈ AC.D ∧ AC.tau (O.biUnion id) = ∑ B ∈ O, AC.tau B
  have cert : (AC.D.powerset.filter (fun O => ¬ valid O)).card = 0 := by
    unfold valid
    decide +kernel
  intro O h
  apply Classical.byContradiction
  intro hn
  have hm : O ∈ AC.D.powerset.filter (fun J => ¬ valid J) := mem_filter.mpr ⟨mem_powerset.mpr h, hn⟩
  rw [card_eq_zero.mp cert] at hm
  exact notMem_empty O hm

theorem apex_finite (n : ℕ) (hn : 0 < n) :
    ∃ G : Finset (Finset (Option (Fin n × Fin 4))),
      Defs.OddSunflowerFree G ∧ ((11:ℚ)/2)^n ≤ 4 * ((n:ℚ)+1) * G.card := by
  obtain ⟨C, F, hf, hsize⟩ := AC.many n hn
  obtain ⟨G, hg, hcard⟩ := AL.lift AC.D AC.tau apex_local C F hf
  exact ⟨G, hg, by rw [hcard]; exact hsize⟩

/-- Here μ is the limsup of the nth roots of the maximum family sizes. -/
theorem apex_bound : ((11:ℝ)/2)^((1:ℝ)/4) ≤ Defs.muOdd :=
  AR.rate apex_finite

theorem apex_decimal : (1.531407:ℝ) < Defs.muOdd :=
  lt_of_lt_of_le AR.decimal apex_bound

#print axioms apex_local
#print axioms apex_finite
#print axioms apex_bound
#print axioms apex_decimal
end OddAdditive
