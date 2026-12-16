module

public import OddAdditive

@[expose] public section

/-! Weighted first moment for the four-point block.
A singleton contributes one possible nonzero upgrade difference, and a triple
has none. Hence the product of the difference boxes has size 2^r when
exactly r coordinates are singletons. We use r+1 parity checks on that layer
and the union-bound lemma from OddAdditive, rather than a matrix rank formula.
-/

open Finset
namespace OddAdditive.AC

abbrev V3 := Fin 3 → ZMod 2

def T : V3 := ![1, 1, 1]

def e : Fin 4 → V3
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![0, 0, 0]

/-- Types: `T` on 3-sets, otherwise the sum of `e` (so `tau {i} = e_i` for `i = 1,2,3`). -/
def tau (X : Finset (Fin 4)) : V3 := if X.card = 3 then T else ∑ p ∈ X, e p

/-- `D4 = {1},{2},{3}` and all four 3-subsets of `[4]` (point 4 is `3 : Fin 4`). -/
def D : Finset (Finset (Fin 4)) :=
  univ.filter (fun X => (X.card = 1 ∧ (3 : Fin 4) ∉ X) ∨ X.card = 3)

lemma nonemptyD : ∀ X ∈ D, X ≠ ∅ := by decide +kernel

def d (X : Finset (Fin 4)) : ℕ := if X.card = 1 then 1 else 0

def S (X : Finset (Fin 4)) : Finset V3 :=
  if X.card = 1 then {0, T - tau X} else {0}

lemma S_zero : ∀ X ∈ D, (0 : Fin 3 → ZMod 2) ∈ S X := by decide +kernel
lemma S_card : ∀ X ∈ D, (S X).card = 2 ^ d X := by decide +kernel
lemma S_add : ∀ X ∈ D, ∀ a ∈ S X, ∀ c ∈ S X, a + c ∈ S X := by decide +kernel
lemma Delta_sub_S : ∀ X ∈ D, ∀ Y ∈ D, X ⊂ Y → tau Y - tau X ∈ S X := by decide +kernel
lemma adm_w : ∀ X ∈ D, ∀ Y ∈ D, X ⊂ Y → tau Y - tau X ≠ 0 := by decide +kernel
lemma tau_notin_S : ∀ X ∈ D, tau X ∉ S X := by decide +kernel
lemma d_le : ∀ X ∈ D, d X ≤ 1 := by decide +kernel
lemma weight_sum : ∑ X ∈ D, ((1 : ℚ) / 2) ^ d X = 11 / 2 := by decide +kernel

lemma span_sub_S {X : Finset (Fin 4)} (hX : X ∈ D) {v : Fin 3 → ZMod 2}
    (hv : v ∈ Submodule.span (ZMod 2) (Delta (↑D : Set (Finset (Fin 4))) tau X)) :
    v ∈ S X := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, hlt, rfl⟩ := hx
    exact Delta_sub_S X hX Y (Finset.mem_coe.1 hY) hlt
  | zero => exact S_zero X hX
  | add x y _ _ hx hy => exact S_add X hX x hx y hy
  | smul a x _ hx =>
    rcases zmod2_cases a with rfl | rfl
    · rw [zero_smul]; exact S_zero X hX
    · rw [one_smul]; exact hx

/-- `r(A) = ∑_i d(A_i)`. -/
def rW {n : ℕ} (A : Finset (Fin n × Fin 4)) : ℕ := ∑ i, d (proj A i)

/-- Candidate members: all of `D^n`. -/
def Cand (n : ℕ) : Finset (Finset (Fin n × Fin 4)) :=
  (univ : Finset (Finset (Fin n × Fin 4))).filter (fun A => ∀ i, proj A i ∈ D)

lemma Cand_eq_image (n : ℕ) :
    Cand n = (Fintype.piFinset (fun _ : Fin n => D)).image emb := by
  ext A
  simp only [Cand, mem_filter, mem_univ, true_and, mem_image, Fintype.mem_piFinset]
  constructor
  · intro h; exact ⟨proj A, h, emb_proj A⟩
  · rintro ⟨X, hX, rfl⟩ i; rw [proj_emb]; exact hX i

lemma emb_injective {n : ℕ} : Function.Injective (emb : (Fin n → Finset (Fin 4)) → _) := by
  intro X Y h
  rw [← proj_emb X, ← proj_emb Y, h]

lemma total_weight (n : ℕ) : ∑ A ∈ Cand n, ((1 : ℚ) / 2) ^ rW A = (11 / 2) ^ n := by
  rw [Cand_eq_image, Finset.sum_image (fun X _ Y _ h => emb_injective h)]
  simp only [rW, proj_emb, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_univ_sum (fun _ : Fin n => D) (fun _ X => ((1 : ℚ) / 2) ^ d X),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, weight_sum]

lemma rW_le {n : ℕ} {A : Finset (Fin n × Fin 4)} (hA : A ∈ Cand n) : rW A ≤ n := by
  have h := (mem_filter.1 hA).2
  calc rW A = ∑ i, d (proj A i) := rfl
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => d_le _ (h i))
    _ = n := by simp

theorem many (n : ℕ) (hn : 0 < n) :
    ∃ (C : Submodule (ZMod 2) (Fin n → Fin 3 → ZMod 2)) (F : Finset (Finset (Fin n × Fin 4))),
      (∀ A ∈ F, A ∈ MaxKH (fun _ => (↑D : Set (Finset (Fin 4)))) (fun _ => tau) C) ∧
      ((11 : ℚ) / 2)^n ≤ 4 * ((n : ℚ) + 1) * F.card := by
  classical
  let C' := Cand n
  have hW1 : ∑ A ∈ C', ((1 : ℚ) / 2) ^ rW A = (11 / 2) ^ n := total_weight n
  -- group by r
  set G : ℕ → Finset (Finset (Fin n × Fin 4)) := fun r => C'.filter (fun A => rW A = r) with hGdef
  have hfib : ∑ r ∈ range (n + 1), ((G r).card : ℚ) * ((1 : ℚ) / 2) ^ r =
      ∑ A ∈ C', ((1 : ℚ) / 2) ^ rW A := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := C') (t := range (n + 1)) (g := rW)
      (fun A hA => mem_range.2 (Nat.lt_succ_of_le (rW_le hA)))]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_congr rfl (fun A hA => by rw [(mem_filter.1 hA).2]), Finset.sum_const,
      nsmul_eq_mul]
  -- pigeonhole over r
  obtain ⟨r, -, hr⟩ : ∃ r ∈ range (n + 1),
      ((11 : ℚ) / 2) ^ n ≤ (n + 1) * (((G r).card : ℚ) * ((1 : ℚ) / 2) ^ r) := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_lt_sum_of_nonempty (s := range (n + 1))
      (f := fun r => ((n : ℚ) + 1) * (((G r).card : ℚ) * ((1 : ℚ) / 2) ^ r))
      (g := fun _ => ((11 : ℚ) / 2) ^ n) ⟨0, by simp⟩ (fun r hr => hcon r hr)
    rw [← Finset.mul_sum, hfib, hW1, Finset.sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith
  -- random code
  obtain ⟨H, hH⟩ := exists_code_many_max (D := fun _ => (↑D : Set (Finset (Fin 4))))
    (tau := fun _ => tau) (G r) r (by
      intro A hA
      obtain ⟨hAC, hAr⟩ := mem_filter.1 hA
      have hpr : ∀ i, proj A i ∈ D := (mem_filter.1 hAC).2
      let i₀ : Fin n := ⟨0, hn⟩
      have hA0 : A ≠ ∅ := by
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 (nonemptyD _ (hpr i₀))
        exact Finset.nonempty_iff_ne_empty.1 ⟨(i₀, p), mem_proj.1 hp⟩
      refine ⟨Fintype.piFinset (fun i => S (proj A i)), ?_, ?_, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro hall
        exact tau_notin_S _ (hpr i₀) (hall i₀)
      · rw [Fintype.mem_piFinset]; exact fun i => S_zero _ (hpr i)
      · rw [Fintype.card_piFinset, Finset.prod_congr rfl (fun i _ => S_card _ (hpr i)),
          Finset.prod_pow_eq_pow_sum]
        exact le_of_eq (by rw [← hAr]; rfl)
      · intro H ht hWH
        refine mem_maxKH_of_disjoint ⟨fun i => Finset.mem_coe.2 (hpr i), ht⟩
          (Finset.nonempty_iff_ne_empty.2 hA0) (fun i h0 => ?_) (fun w hwC hspan => ?_)
        · obtain ⟨Y, hY, hlt, h0'⟩ := h0
          exact adm_w _ (hpr i) Y (Finset.mem_coe.1 hY) hlt h0'.symm
        · by_contra hw0
          refine hWH w ?_ hw0 hwC
          rw [Fintype.mem_piFinset]
          exact fun i => span_sub_S (hpr i) (hspan i))
  refine ⟨codeOf H, (G r).filter (fun A => A ∈ MaxKH (fun _ => (↑D : Set (Finset (Fin 4))))
    (fun _ => tau) (codeOf H)), ?_, ?_⟩
  · exact fun A hA => (mem_filter.1 hA).2
  · set Fc := ((G r).filter (fun A => A ∈ MaxKH (fun _ => (↑D : Set (Finset (Fin 4))))
      (fun _ => tau) (codeOf H))).card
    have hq : ((G r).card : ℚ) ≤ (Fc : ℚ) * 2 ^ (r + 2) := by exact_mod_cast hH
    have h2 : ((2 : ℚ) ^ r) * ((1 : ℚ) / 2) ^ r = 1 := by rw [← mul_pow]; norm_num
    have hpos : (0 : ℚ) ≤ ((1 : ℚ) / 2) ^ r := by positivity
    have hGr : ((G r).card : ℚ) * ((1 : ℚ) / 2) ^ r ≤ 4 * Fc := by
      calc ((G r).card : ℚ) * ((1 : ℚ) / 2) ^ r ≤ (Fc : ℚ) * 2 ^ (r + 2) * ((1 : ℚ) / 2) ^ r :=
            mul_le_mul_of_nonneg_right hq hpos
        _ = 4 * Fc * ((2 : ℚ) ^ r * ((1 : ℚ) / 2) ^ r) := by ring
        _ = 4 * Fc := by rw [h2, mul_one]
    have hn : (0 : ℚ) ≤ n + 1 := by positivity
    calc ((11 : ℚ) / 2) ^ n ≤ (n + 1) * (((G r).card : ℚ) * ((1 : ℚ) / 2) ^ r) := hr
      _ ≤ (n + 1) * (4 * Fc) := mul_le_mul_of_nonneg_left hGr hn
      _ = 4 * (n + 1) * Fc := by ring


#print axioms many
end OddAdditive.AC
