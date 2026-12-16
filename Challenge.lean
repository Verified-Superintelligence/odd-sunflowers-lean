module

public import Mathlib

@[expose] public section

open Finset

namespace OddAdditive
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

open Filter

/-- The extra point is none and the other points are pairs of a block and a position. -/
theorem apex_finite (n : ℕ) (hn : 0 < n) :
    ∃ G : Finset (Finset (Option (Fin n × Fin 4))),
      Defs.OddSunflowerFree G ∧ ((11:ℚ)/2)^n ≤ 4 * ((n:ℚ)+1) * G.card := by
  sorry

/-- The growth bound holds for the lower limit over all ground-set sizes. -/
theorem apex_liminf : ((11:ℝ)/2)^((1:ℝ)/4) ≤
    liminf (fun N : ℕ => (Defs.fOdd N : ℝ)^((1:ℝ)/N)) atTop := by
  sorry

/-- A strict rational lower bound for the upper limit. -/
theorem apex_decimal : (1.531407:ℝ) < Defs.muOdd := by
  sorry

end OddAdditive
