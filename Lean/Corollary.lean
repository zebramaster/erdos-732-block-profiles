import General

namespace E732
open Real Filter Topology

/-- Answer to the question after Theorem 3.3 of Colbourn, Phelps and Rödl.
The coefficient is chosen before the minimum block size. -/
theorem cpr {c : ℝ} (hc : c < 1/2) :
    ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in atTop,
      exp (c * √(n:ℝ) * log n) ≤ ((minProfiles n k).card : ℝ) := by
  intro k hk
  obtain ⟨_,_,hpos⟩ := fixed_k_bounds hk
  have ht := (fixed_k_limit hk).eventually (Ioi_mem_nhds hc)
  filter_upwards [ht,hpos,eventually_gt_atTop 1] with n ho hN hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hx : 0 < √(n:ℝ)*log n := mul_pos (sqrt_pos.mpr (by linarith)) (log_pos hn')
  have hq : c < log ((minProfiles n k).card : ℝ) / (√(n:ℝ)*log n) := ho
  have hz : 0 < ((minProfiles n k).card : ℝ) := by exact_mod_cast hN.1
  rw [← le_log_iff_exp_le hz,mul_assoc]
  exact ((lt_div_iff₀ hx).mp hq).le

/-- The identical coefficient is also an upper threshold for every k. -/
theorem upper_fixed {c : ℝ} (hc : 1/2 < c) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ((minProfiles n k).card : ℝ) < exp (c * √(n:ℝ) * log n) := by
  obtain ⟨_,_,hpos⟩ := fixed_k_bounds hk
  have ht := (fixed_k_limit hk).eventually (Iio_mem_nhds hc)
  filter_upwards [ht,hpos,eventually_gt_atTop 1] with n ho hN hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hx : 0 < √(n:ℝ)*log n := mul_pos (sqrt_pos.mpr (by linarith)) (log_pos hn')
  have hq : log ((minProfiles n k).card : ℝ) / (√(n:ℝ)*log n) < c := ho
  have hz : 0 < ((minProfiles n k).card : ℝ) := by exact_mod_cast hN.1
  rw [← log_lt_iff_lt_exp hz,mul_assoc]
  exact (div_lt_iff₀ hx).mp hq
end E732
