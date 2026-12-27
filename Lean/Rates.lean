import Upper
import Prescribe

namespace E732
open Real Finset Filter

theorem row_estimate {n p L : ℕ} (hp : Nat.Prime p) (hn : n < p^2)
    (large : 2*((L:ℝ)+1) ≤ √(n:ℝ)) (hsize : (p:ℝ) ≤ 2*√(n:ℝ))
    (hgap : ((p:ℝ)-√(n:ℝ))*log (√(n:ℝ)) ≤ √(n:ℝ)) :
    L+1 ≤ n/p ∧ 2*L ≤ p ∧
    (((n/p-1 : ℕ):ℝ) ≤ √(n:ℝ)) ∧
    (√(n:ℝ) - ((n/p-1 : ℕ):ℝ))*log (√(n:ℝ)) ≤ 3*√(n:ℝ) := by
  let x := √(n:ℝ)
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hx0 : 0 < x := by linarith
  have hxp : x ≤ (p:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hn.le⟩
  have he : x^2 = (n:ℝ) := sq_sqrt (by positivity)
  have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hL : L+1 ≤ n/p := by
    rw [Nat.le_div_iff_mul_le hp.pos]
    have h1 := mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ (L:ℝ)+1)
    have h2 := mul_le_mul_of_nonneg_right large hx0.le
    exact_mod_cast (show ((L:ℝ)+1)*p ≤ (n:ℝ) by unfold x at *; nlinarith only [h1,h2,he])
  have hpl : 2*L ≤ p := by
    exact_mod_cast (show 2*(L:ℝ) ≤ p by unfold x at hxp; linarith)
  refine ⟨hL,hpl,?_,?_⟩
  · have hnm : ((n/p-1:ℕ):ℝ)*p ≤ n := by
      exact_mod_cast ((Nat.mul_le_mul_right p (Nat.sub_le (n/p) 1)).trans (Nat.div_mul_le_self n p))
    apply le_of_mul_le_mul_right _ hpp
    change _ ≤ x * (p:ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hxp hx0.le]
  · have hq : (n:ℝ) ≤ ((n/p:ℕ)+1:ℝ)*p := by
      have h := (Nat.lt_mul_div_succ n hp.pos).le
      rw [mul_comm] at h
      exact_mod_cast h
    have hq' : (n:ℝ) ≤ (((n/p-1:ℕ):ℝ)+2)*p := by
      rw [Nat.cast_sub (by omega : 1 ≤ n/p), Nat.cast_one]
      linarith
    have hmin : x - ((n/p-1:ℕ):ℝ) ≤ (p:ℝ)-x+2 := by
      apply le_of_mul_le_mul_right _ hpp
      nlinarith only [he,hq',sq_nonneg ((p:ℝ)-x)]
    have h1 := mul_le_mul_of_nonneg_right hmin (log_nonneg hx)
    unfold x at *
    linarith [log_le_sub_one_of_pos hx0]

theorem lower_logs {x : ℝ} {D a m M : ℕ} (hx : 1 ≤ x) (hd : 0 < D)
    (ha : x ≤ (D:ℝ)*a) (hmax : (m:ℝ) ≤ x)
    (hgap : (x-m)*log x ≤ 3*x) :
    x*log x - ((M:ℝ)+3+log D)*x ≤ log (((a+1)^(m-M):ℕ):ℝ) := by
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd
  have ha1 : x ≤ (D:ℝ)*((a+1:ℕ):ℝ) := by push_cast; linarith
  have hlog := log_le_log (by linarith) ha1
  rw [log_mul (by positivity) (by positivity)] at hlog
  have h1 : (m:ℝ) ≤ ((m-M:ℕ):ℝ) + M := by
    exact_mod_cast (show m ≤ m-M+M by omega)
  have h2 : ((m-M:ℕ):ℝ) ≤ x :=
    le_trans (by exact_mod_cast Nat.sub_le m M) hmax
  rw [Nat.cast_pow,log_pow]
  linarith only [hgap,mul_le_mul_of_nonneg_right h1 (log_nonneg hx),
    mul_le_mul_of_nonneg_right h2 (log_nonneg hd1),
    mul_le_mul_of_nonneg_left (show log x - log D ≤ log ((a+1:ℕ):ℝ) by linarith)
      (Nat.cast_nonneg (α:=ℝ) (m-M)),
    mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (show 0 < x by linarith)).trans
      (sub_le_self _ (by norm_num))) (Nat.cast_nonneg (α:=ℝ) M)]

theorem upper_logs {n k : ℕ} (hx : 1 ≤ √(n:ℝ))
    (hpos : (0:ℝ) < ((minProfiles n k).card:ℝ)) :
    log ((minProfiles n k).card : ℝ) ≤ √(n:ℝ)*log (√(n:ℝ)) + 23*√(n:ℝ) := by
  have hU : ((minProfiles n k).card:ℝ) ≤ (Hypergraph.blockSizeProfiles n).card := by
    exact_mod_cast card_le_card (minProfiles_subset n k)
  have hlog := log_le_log hpos (hU.trans (upper_sqrt n))
  rw [log_exp] at hlog
  have hx0 : 0 < √(n:ℝ) := by linarith
  have hinc := log_le_log (by positivity : 0 < √(n:ℝ)+1)
    (show √(n:ℝ)+1 ≤ 2*√(n:ℝ) by linarith)
  rw [log_mul (by norm_num) hx0.ne'] at hinc
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hinc' : log (√(n:ℝ)+1) ≤ 1+log (√(n:ℝ)) := by linarith
  linarith [mul_le_mul_of_nonneg_left hinc' (show 0 ≤ √(n:ℝ)+1 by positivity),
    log_le_sub_one_of_pos hx0]
end E732
