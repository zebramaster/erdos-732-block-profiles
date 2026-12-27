import Analytic
import Encode
import Budget

namespace E732
open Finset Real

theorem cost {n q : ℕ} (hq : 0 < q) (hn : n ≤ q^2)
    (H : Finset (Finset (Fin n))) (h : H.IsPairwiseBalancedDesign) :
    (∑ e ∈ H, weight q e.card) ≤ 3*(q:ℝ) := by
  have hn' : (n:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast hn
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 2
  calc
    _ ≤ ∑ e ∈ H, ((e.card:ℝ)^2/(q:ℝ)^3 + ((e.card-q:ℕ):ℝ)/q) := by
      apply sum_le_sum
      intro e _
      unfold weight
      split
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ ≤ 2*(q:ℝ) + q := by
      rw [sum_add_distrib, ← sum_div, ← sum_div]
      apply add_le_add
      · rw [div_le_iff₀ (by positivity)]
        linarith only [hs, square_budget h]
      · rw [div_le_iff₀ (by positivity)]
        linarith only [excess_budget h hn, hn']
    _ = _ := by ring

/-- The finite upper bound applies for every positive integer q with n ≤ q². -/
theorem upper {n q : ℕ} (hq : 0 < q) (hn : n ≤ q^2) :
    ((Hypergraph.blockSizeProfiles n).card : ℝ) ≤
      exp ((q:ℝ)*log q + 10*q) := by
  apply (profile_bound n q (weight q) (weight_pos hq) _ (cost hq hn)).trans
  refine exp_le_exp.mpr ?_
  change 3*(q:ℝ) + (∑ j ∈ range (q+n), loss (weight q (j+1))) ≤ _
  rw [sum_range_add]
  linarith only [small_sum q hq, large_sum q n hq]

theorem upper_sqrt (n : ℕ) :
    ((Hypergraph.blockSizeProfiles n).card : ℝ) ≤
      exp ((√n+1)*log (√n+1) + 10*(√n+1)) := by
  let q := n.sqrt + 1
  have hn : n ≤ q^2 := by simpa [q, sq] using (Nat.lt_succ_sqrt n).le
  apply (upper (by unfold q; omega : 0 < q) hn).trans
  have hq : (q:ℝ) ≤ √n+1 := by
    unfold q
    rw [Nat.cast_add, Nat.cast_one]
    apply add_le_add_left
    apply le_sqrt_of_sq_le
    exact_mod_cast (show n.sqrt^2 ≤ n by simpa [sq] using Nat.sqrt_le n)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by unfold q; omega)
  exact exp_le_exp.mpr (add_le_add (mul_le_mul hq (log_le_log (by linarith) hq)
    (log_nonneg h1) (by positivity)) (by linarith))

#print axioms E732.upper_sqrt
end E732
