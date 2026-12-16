module

public import ApexBound

@[expose] public section

namespace OddAdditive
open Filter Finset Topology

/-- Padding by unused points preserves freeness. -/
theorem osf_embed {β γ : Type*} [DecidableEq β] [DecidableEq γ] (e : β ↪ γ)
    (F : Finset (Finset β)) (hF : Defs.OddSunflowerFree F) :
    Defs.OddSunflowerFree
      (F.map ⟨fun A => A.map e, Finset.map_injective _⟩) := by
  set φ : Finset β ↪ Finset γ := ⟨fun A => A.map e, Finset.map_injective _⟩
  intro G' hG' hodd
  set G := F.filter (fun A => φ A ∈ G')
  have hGmap : G.map φ = G' := by
    ext y
    simp only [Finset.mem_map, G, mem_filter]
    constructor
    · rintro ⟨A, ⟨-, hA⟩, rfl⟩; exact hA
    · intro hy
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 (hG' hy)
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

theorem apex_pad (c : ℝ) (_hc0 : 0 ≤ c) (hc : c ^ 4 < 11 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 4*n+1 ≤ N → c ^ (4*n+4) ≤ (Defs.fOdd N : ℝ) := by
  set ρ : ℝ := c ^ 4 / (11 / 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by norm_num)]; exact hc
  have h1 := tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hlim : Tendsto (fun n : ℕ => 4 * c^4 * (n * ρ ^ n + ρ ^ n))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul (4 * c^4)
  filter_upwards [(tendsto_order.1 hlim).2 1 one_pos, eventually_gt_atTop 0] with n hn hn0
  intro N hN
  obtain ⟨G, hG, hcard⟩ := apex_finite n hn0
  let e : Option (Fin n × Fin 4) ≃ Fin (4*n+1) :=
    Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
  have hle := card_le_fOdd (osf_embed (e.toEmbedding.trans (Fin.castLEEmb hN)) G hG)
  rw [Finset.card_map] at hle
  have hR : ((11 : ℝ) / 2) ^ n ≤ 4 * (n + 1) * G.card := by
    have h := (Rat.cast_le (K := ℝ)).2 hcard
    push_cast at h
    exact h
  have hcn : c ^ (4 * n) = ρ ^ n * (11 / 2) ^ n := by
    rw [pow_mul, ← mul_pow, hρ, div_mul_cancel₀ _ (by norm_num)]
  apply le_trans _ (show (G.card : ℝ) ≤ Defs.fOdd N by exact_mod_cast hle)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * (n + 1) by positivity)
  calc
    4 * (n + 1) * c ^ (4 * n + 4) =
        (4 * c^4 * (n * ρ ^ n + ρ ^ n)) * (11 / 2) ^ n := by rw [pow_add, hcn]; ring
    _ ≤ 1 * (11 / 2) ^ n := mul_le_mul_of_nonneg_right hn.le (by positivity)
    _ ≤ 4 * (n + 1) * G.card := by simpa using hR

/-- All ground-set sizes, including those outside the construction subsequence. -/
theorem apex_liminf : ((11:ℝ)/2)^((1:ℝ)/4) ≤
    liminf (fun N : ℕ => (Defs.fOdd N : ℝ)^((1:ℝ)/N)) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => ((Defs.fOdd N : ℝ) ^ ((1 : ℝ) / N))) :=
    isBoundedUnder_of ⟨2, fun N => fOdd_rpow_le_two N⟩
  by_contra! h
  have h1 : (1:ℝ) < ((11:ℝ)/2)^((1:ℝ)/4) := lt_trans (by norm_num) AR.decimal
  obtain ⟨c, hc, hlt⟩ := exists_between (max_lt h1 h)
  have hc1 := (max_lt_iff.mp hc).1.le
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hc4 : c^4 < 11/2 := by
    calc c^4 < (((11:ℝ)/2)^((1:ℝ)/4))^(4:ℕ) := pow_lt_pow_left₀ hlt hc0 (by norm_num)
      _ = 11/2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  apply (not_le_of_gt (max_lt_iff.mp hc).2)
  apply le_liminf_of_le hbdd.isCoboundedUnder_ge
  obtain ⟨k,hk⟩ := eventually_atTop.1 (apex_pad c hc0 hc4)
  filter_upwards [eventually_ge_atTop (4*k+1)] with N hN
  let n := (N-1)/4
  have hsize : c^N ≤ (Defs.fOdd N : ℝ) :=
    le_trans (pow_le_pow_right₀ hc1 (show N ≤ 4*n+4 by unfold n; omega))
      (hk n (by unfold n; omega) N (by unfold n; omega))
  calc c = (c^N)^((1:ℝ)/N) := by rw [one_div, Real.pow_rpow_inv_natCast hc0 (by omega)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsize (by positivity)

#print axioms apex_liminf
end OddAdditive
