import Base

/-! A counting bound for nonnegative integer vectors subject to a weighted budget. -/

namespace E732
open Finset

/-- Bound a finite geometric sum by its full geometric series. -/
private lemma geometric_bound (w : ℝ) (hw : 0 < w) (n : ℕ) :
    (∑ k ∈ range n, Real.exp (-w) ^ k) ≤ Real.exp (-Real.log (1 - Real.exp (-w))) := by
  have hr : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hw)
  have hp := sub_pos.mpr hr
  rw [Real.exp_neg (Real.log _), Real.exp_log hp, ← one_div, le_div_iff₀ hp,
    geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

/-- Enclose the vectors in a finite coordinate box and factor the sum over it.
    This argument also covers the empty family and an empty index type. -/
theorem count_bound {ι : Type} [Fintype ι] (S : Finset (ι → ℕ)) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (B : ℝ) (h : ∀ a ∈ S, (∑ i, w i * (a i : ℝ)) ≤ B) :
    (S.card : ℝ) ≤ Real.exp (B + ∑ i, -Real.log (1 - Real.exp (-w i))) := by
  classical
  let box (i : ι) := range (S.sup (fun a => a i) + 1)
  have inside : S ⊆ Fintype.piFinset box := by
    intro a ha
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun z => z i) ha))
  let g (i : ι) (k : ℕ) := Real.exp (-w i) ^ k
  have positive (i : ι) (k : ℕ) : 0 ≤ g i k := pow_nonneg (Real.exp_pos _).le _
  have majorant (a : ι → ℕ) (ha : a ∈ S) : 1 ≤ Real.exp B * ∏ i, g i (a i) := by
    have eq : (∏ i, g i (a i)) = Real.exp (-(∑ i, w i * (a i : ℝ))) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      refine prod_congr rfl fun i _ => ?_
      unfold g
      rw [← Real.exp_nat_mul, mul_neg, mul_comm]
    rw [eq, ← Real.exp_add, Real.one_le_exp_iff]
    exact sub_nonneg.mpr (h a ha)
  calc
    (S.card : ℝ) = ∑ _a ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ S, Real.exp B * ∏ i, g i (a i) := sum_le_sum majorant
    _ = Real.exp B * ∑ a ∈ S, ∏ i, g i (a i) := (mul_sum _ _ _).symm
    _ ≤ Real.exp B * ∑ a ∈ Fintype.piFinset box, ∏ i, g i (a i) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact sum_le_sum_of_subset_of_nonneg inside fun a _ _ =>
        prod_nonneg fun i _ => positive i (a i)
    _ = Real.exp B * ∏ i, ∑ k ∈ box i, g i k := by rw [prod_univ_sum box g]
    _ ≤ Real.exp (B + ∑ i, -Real.log (1 - Real.exp (-w i))) := by
      rw [Real.exp_add, Real.exp_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact prod_le_prod (fun i _ => sum_nonneg fun k _ => positive i k)
        (fun i _ => geometric_bound (w i) (hw i) _)

end E732
