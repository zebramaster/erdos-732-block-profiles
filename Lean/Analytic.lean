import Base

/-! Explicit bounds for the logarithms of the two geometric products. -/
namespace E732
open Finset Real
noncomputable section

def loss (x : ℝ) := -log (1 - exp (-x))

def weight (q r : ℕ) : ℝ :=
  if r ≤ q then (r : ℝ)^2 / (q : ℝ)^3 else ((r - q : ℕ) : ℝ) / q

theorem weight_pos {q : ℕ} (hq : 0 < q) (j : ℕ) : 0 < weight q (j+1) := by
  unfold weight
  split
  · positivity
  · have : 0 < j+1-q := by omega
    positivity

private theorem sum_log_ge (q : ℕ) (hq : 0 < q) :
    (q : ℝ) * log q - q ≤ ∑ i ∈ range q, log ((i : ℝ) + 1) := by
  have fq : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have t := log_le_log (by positivity) (pow_div_factorial_le_exp (q : ℝ) (by positivity) q)
  rw [log_exp, log_div (by positivity) fq.ne', log_pow,
      ← prod_range_add_one_eq_factorial, Nat.cast_prod, log_prod (by intros; positivity)] at t
  push_cast at t
  linarith

private theorem loss_le {x y : ℝ} (hx : 0 < x) (hy : 1 ≤ y * (1 - exp (-x))) :
    loss x ≤ log y := by
  have hd : 0 < 1 - exp (-x) := by rw [sub_pos, exp_lt_one_iff]; linarith
  unfold loss
  rw [← log_inv]
  exact log_le_log (by positivity) ((inv_le_iff_one_le_mul₀ hd).mpr hy)

private theorem small_loss {x q : ℝ} (hx : 0 < x) (h : x ≤ q) (hq : 1 ≤ q) :
    loss (x^2/q^3) ≤ log 2 + 3 * log q - 2 * log x := by
  have q0 : 0 < q := by linarith
  let t := x^2/q^3
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_left₀ hx.le h 2).trans (pow_le_pow_right₀ hq (by decide : 2 ≤ 3))
  calc
    _ ≤ log (2/t) := by
      apply loss_le ht
      rw [exp_neg]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp t)
        (show 0 ≤ 2-t by linarith)]
    _ = _ := by
      rw [log_div (by norm_num) ht.ne']
      unfold t
      rw [log_div (by positivity) (by positivity), log_pow, log_pow]
      ring

theorem small_sum (q : ℕ) (hq : 0 < q) :
    (∑ i ∈ range q, loss (weight q (i+1))) ≤ (q : ℝ) * log q + 3 * q := by
  calc
    _ ≤ ∑ i ∈ range q, (log 2 + 3 * log q - 2 * log ((i : ℝ)+1)) := by
      refine sum_le_sum fun i hi => ?_
      have hiq : i+1 ≤ q := mem_range.mp hi
      rw [weight, if_pos hiq, Nat.cast_add, Nat.cast_one]
      exact small_loss (by positivity) (by exact_mod_cast hiq) (by exact_mod_cast hq)
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      have t : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith [sum_log_ge q hq, mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) q)]

/-- The difference of two logarithms will telescope over a shift of 2q. -/
private theorem large_loss {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    loss (x/q) ≤ (log (x + 2*q) - log x) -
      (log (x + 2*q + 2*q) - log (x + 2*q)) := by
  have h : 0 < x/q := by positivity
  calc
    _ ≤ log ((x + 2*q)^2 / (x * (x + 2*q + 2*q))) := by
      apply loss_le h
      have he : (1 + x/(2*q))^2 ≤ exp (x/q) := by
        rw [show x/q = x/(2*q) + x/(2*q) by ring, exp_add, sq]
        have ha := add_one_le_exp (x/(2*q))
        rw [add_comm] at ha
        exact mul_self_le_mul_self (by positivity) ha
      rw [exp_neg]
      field_simp at he ⊢
      linarith
    _ = _ := by
      rw [log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity)]
      ring

private theorem shift_le (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (m n : ℕ) :
    (∑ i ∈ range n, (g i - g (m+i))) ≤ ∑ i ∈ range m, g i := by
  have h := sum_range_add g m n
  rw [add_comm m n, sum_range_add] at h
  rw [sum_sub_distrib]
  linarith [sum_nonneg (s := range m) (f := fun i => g (n+i)) (fun i _ => hg _)]

theorem large_sum (q n : ℕ) (hq : 0 < q) :
    (∑ i ∈ range n, loss (weight q (q+i+1))) ≤ 4 * (q : ℝ) := by
  let g (i : ℕ) := log ((i : ℝ)+1+2*q) - log ((i : ℝ)+1)
  have hg (i : ℕ) : 0 ≤ g i :=
    sub_nonneg.mpr (log_le_log (by positivity) (le_add_of_nonneg_right (by positivity)))
  calc
    _ ≤ ∑ i ∈ range n, (g i - g (2*q+i)) := by
      refine sum_le_sum fun i _ => ?_
      rw [weight, if_neg (by omega), show q+i+1-q = i+1 by omega]
      simp only [g, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      rw [show 2*(q:ℝ)+i+1 = (i:ℝ)+1+2*q by ring]
      exact large_loss (by positivity) (by positivity)
    _ ≤ ∑ i ∈ range (2*q), g i := shift_le g hg _ _
    _ ≤ ∑ i ∈ range (2*q), (log (2*(2*(q:ℝ))) - log ((i:ℝ)+1)) := by
      refine sum_le_sum fun i hi => sub_le_sub ?_ le_rfl
      have h : (i : ℝ)+1 ≤ 2*(q:ℝ) := by exact_mod_cast (show i+1 ≤ 2*q from mem_range.mp hi)
      exact log_le_log (by positivity) (by linarith)
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
          log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
      have t := sum_log_ge (2*q) (by omega)
      push_cast at t ⊢
      have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) q)]

end
end E732
