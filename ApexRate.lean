module

public import OddAdditive

@[expose] public section

namespace OddAdditive.AR
open Filter Topology

/-- The common point contributes a single extra factor c to the comparison,
absorbed along with the linear loss by the exponential slack. -/
theorem apex_eventually (lower : ∀ n : ℕ, 0 < n → ∃ G : Finset (Finset (Option (Fin n × Fin 4))),
    Defs.OddSunflowerFree G ∧ ((11:ℚ)/2)^n ≤ 4 * ((n:ℚ)+1) * G.card)
    (c : ℝ) (_hc0 : 0 ≤ c) (hc : c ^ 4 < 11 / 2) :
    ∀ᶠ n in atTop, c ^ (4 * n + 1) ≤ (Defs.fOdd (4 * n + 1) : ℝ) := by
  set ρ : ℝ := c ^ 4 / (11 / 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by norm_num)]; exact hc
  have h1 := tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hlim : Tendsto (fun n : ℕ => 4 * c * (n * ρ ^ n + ρ ^ n))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul (4 * c)
  filter_upwards [(tendsto_order.1 hlim).2 1 one_pos, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨G, hG, hcard⟩ := lower n hn0
  let e : Option (Fin n × Fin 4) ≃ Fin (4*n+1) :=
    Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
  have hle := card_le_fOdd (osf_map e G hG)
  rw [Finset.card_map] at hle
  have hR : ((11 : ℝ) / 2) ^ n ≤ 4 * (n + 1) * G.card := by
    have h := (Rat.cast_le (K := ℝ)).2 hcard
    push_cast at h
    exact h
  have hcn : c ^ (4 * n) = ρ ^ n * (11 / 2) ^ n := by
    rw [pow_mul, ← mul_pow, hρ, div_mul_cancel₀ _ (by norm_num)]
  apply le_trans _ (show (G.card : ℝ) ≤ Defs.fOdd (4*n+1) by exact_mod_cast hle)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * (n + 1) by positivity)
  calc
    4 * (n + 1) * c ^ (4 * n + 1) =
        (4 * c * (n * ρ ^ n + ρ ^ n)) * (11 / 2) ^ n := by rw [pow_succ, hcn]; ring
    _ ≤ 1 * (11 / 2) ^ n := mul_le_mul_of_nonneg_right hn.le (by positivity)
    _ ≤ 4 * (n + 1) * G.card := by simpa using hR

theorem rate (lower : ∀ n : ℕ, 0 < n → ∃ G : Finset (Finset (Option (Fin n × Fin 4))),
    Defs.OddSunflowerFree G ∧ ((11:ℚ)/2)^n ≤ 4 * ((n:ℚ)+1) * G.card) : ((11 : ℝ) / 2) ^ ((1 : ℝ) / 4) ≤ Defs.muOdd := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => ((Defs.fOdd N : ℝ) ^ ((1 : ℝ) / N))) :=
    isBoundedUnder_of ⟨2, fun N => fOdd_rpow_le_two N⟩
  have key : ∀ c : ℝ, 0 ≤ c → c ^ 4 < 11 / 2 → c ≤ Defs.muOdd := by
    intro c hc0 hc
    apply le_limsup_of_frequently_le _ hbdd
    rw [frequently_atTop]
    intro a
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (apex_eventually lower c hc0 hc)
    set n := max n0 (max a 1)
    refine ⟨4 * n + 1, ?_, ?_⟩
    · have : a ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    · have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
      have hN : 4 * n + 1 ≠ 0 := by omega
      have h1 := hn0 n (le_max_left _ _)
      calc c = (c ^ (4 * n + 1)) ^ ((1 : ℝ) / ((4 * n + 1 : ℕ) : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast hc0 hN]
        _ ≤ (Defs.fOdd (4 * n + 1) : ℝ) ^ ((1 : ℝ) / ((4 * n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hmu0 : 0 ≤ Defs.muOdd := key 0 le_rfl (by norm_num)
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hc0 : 0 ≤ c := le_trans hmu0 hc1.le
  have h4 : (((11 : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 11 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc4 : c ^ 4 < 11 / 2 := by
    calc c ^ 4 < (((11 : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ hc2 hc0 (by norm_num)
      _ = 11 / 2 := h4
  have := key c hc0 hc4
  linarith

theorem decimal : (1.531407 : ℝ) < ((11 : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
  by_contra! h
  have he : (((11 : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 11 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hp := pow_le_pow_left₀ (by positivity) h 4
  rw [he] at hp
  norm_num at hp

end OddAdditive.AR
