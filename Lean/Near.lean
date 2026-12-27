/-
The exponential decay reduction was adapted from
PrimeGapsTheory/NumberTheory/PNT.lean (Axiom Math, 2026, Apache 2.0).
-/
import PrimeInput
import PrimeNumberTheoremAnd.StrongPNT

/-! Short-interval consequences of the prime number theorem with error term.
We apply the estimate for the first Chebyshev function at both endpoints
of short intervals below and above the square root of n. -/

namespace E732
open Filter Real Asymptotics

private theorem theta_log (m : ℕ) {r : ℝ} (hr : 0 < r)
    (pnt : ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / r))) :
    (Chebyshev.theta - id) =o[atTop] fun x : ℝ => x / (log x)^m := by
  obtain ⟨c,hc,hp⟩ := pnt
  have ht : Tendsto (fun x : ℝ => log x ^ ((1:ℝ) / r)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_log_atTop
  have hd : (fun x : ℝ => Real.exp (-c * log x ^ ((1:ℝ)/r))) =o[atTop]
      (fun x => 1/(log x)^m) := by
    apply ((isLittleO_exp_neg_mul_rpow_atTop hc (-(r*m))).comp_tendsto ht).congr' .rfl
    filter_upwards [eventually_gt_atTop 1] with x hx
    dsimp
    rw [Real.rpow_neg (Real.rpow_pos_of_pos (log_pos hx) _).le,
      ← Real.rpow_mul (log_nonneg hx.le), show 1/r*(r*m) = (m:ℝ) by field_simp,
      Real.rpow_natCast, one_div]
  have ha : (Chebyshev.psi - id) =o[atTop] (fun x : ℝ => x/(log x)^m) := by
    apply hp.trans_isLittleO
    simpa only [one_div, div_eq_mul_inv, one_mul] using
      (isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO hd
  have hs : Real.sqrt =o[atTop] (fun x : ℝ => x/(log x)^m) := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop 1,
      (isLittleO_log_rpow_rpow_atTop m (show (0:ℝ) < 1/2 by norm_num)).bound hε] with x hx hx'
    have hl := pow_pos (log_pos hx) m
    have hn : 0 ≤ x := by linarith
    dsimp at hx' ⊢
    rw [Real.rpow_natCast, abs_of_nonneg hl.le, ← sqrt_eq_rpow,
      abs_of_nonneg (sqrt_nonneg _)] at hx'
    rw [abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (div_nonneg hn hl.le),
      ← mul_div_assoc, le_div_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hx' (sqrt_nonneg x),
      congrArg (fun t => ε*t) (Real.sq_sqrt hn)]
  have hb := Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hs
  exact (ha.sub hb).congr' (by filter_upwards with x; simp) .rfl


private theorem prime_theta {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ y := by
  by_contra! hnone
  have hset : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime = (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.le_floor_iff hx,
      Nat.le_floor_iff (hx.trans hxy)]
    refine ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hxy⟩,h.2⟩,fun h => ⟨⟨h.1.1,?_⟩,h.2⟩⟩
    exact le_of_not_gt fun hp => (hnone p h.2 hp).not_ge h.1.2
  unfold Chebyshev.theta at h
  rw [hset] at h
  exact (lt_irrefl _ h)

private theorem theta_near
    (ht : (Chebyshev.theta - id) =o[atTop] fun x : ℝ => x / log x) : NearPrimes := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 (ht.bound (show (0:ℝ) < 1/4 by norm_num))
  let M := 2*(|X|+Real.exp 2+1)
  filter_upwards [eventually_ge_atTop ⌈M^2⌉₊] with n hn
  let y := √(n:ℝ)
  have hn' : M^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hm : 0 < M := by unfold M; positivity
  have hy : M ≤ y := (Real.le_sqrt hm.le (by positivity)).mpr hn'
  have hy₀ : 0 < y := hm.trans_le hy
  have hlog : 2 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy₀]
    unfold M at hy
    linarith [Real.exp_pos 2, abs_nonneg X]
  have hl : 0 < Real.log y := by linarith
  let x := y-y/Real.log y
  have hu : x ≤ y := sub_le_self y (div_nonneg hy₀.le hl.le)
  have hd : y/Real.log y ≤ y/2 := div_le_div_of_nonneg_left hy₀.le (by norm_num) hlog
  have hx₂ : y ≤ 2*x := by unfold x; linarith
  have hx : X ≤ x := by unfold M at hy; linarith [le_abs_self X, Real.exp_pos 2]
  have hx₁ : 1 < x := by unfold M at hy; linarith [abs_nonneg X, Real.exp_pos 2]
  have hx₀ : 0 < x := by linarith
  have hs : y ≤ x^2 := by
    have hx₂' : 2 ≤ x := by
      unfold M at hy
      linarith [abs_nonneg X, Real.add_one_le_exp 2]
    nlinarith
  have hcomp := Real.log_le_log hy₀ hs
  rw [Real.log_pow, Nat.cast_ofNat] at hcomp
  have hstep : x/log x ≤ 2*(y/log y) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (log_pos hx₁) hl]
    nlinarith [mul_le_mul_of_nonneg_right hu hl.le,
      mul_le_mul_of_nonneg_left hcomp hy₀.le]
  have bound (u : ℝ) (h₁ : 1 < u) (h₂ : X ≤ u) :
      |Chebyshev.theta u - u| ≤ (1/4)*(u/log u) := by
    simpa only [Pi.sub_apply, id_eq, norm_eq_abs,
      abs_of_pos (div_pos (by linarith : 0 < u) (log_pos h₁))] using hX u h₂
  have hgap := div_pos hy₀ hl
  have hc : Chebyshev.theta x < Chebyshev.theta y := by
    linarith only [(abs_le.mp (bound x hx₁ hx)).2,
      (abs_le.mp (bound y (hx₁.trans_le hu) (hx.trans hu))).1, hstep, hgap,
      show x = y-y/log y from rfl]
  obtain ⟨p,hp,hpx,hpy⟩ := prime_theta hx₀.le hu hc
  have hsq : (p:ℝ)^2 ≤ n := (Real.le_sqrt (by positivity) (by positivity)).mp hpy
  refine ⟨p,hp,by exact_mod_cast hsq, hx₂.trans (by gcongr), ?_⟩
  change (y - (p:ℝ))*Real.log y ≤ y
  calc
    _ ≤ y/Real.log y * Real.log y :=
      mul_le_mul_of_nonneg_right (by unfold x at hpx; linarith) hl.le
    _ = y := div_mul_cancel₀ _ hl.ne'

theorem near_primes : NearPrimes := by
  apply theta_near
  simpa only [pow_one] using theta_log 1 (r:=2) (by norm_num) StrongPNT

#print axioms E732.near_primes


/-- The interval length in Dusart's bound, with an unspecified threshold. -/
theorem dusart_eventually : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧
    (p:ℝ) ≤ x + x / (25*(Real.log x)^2) := by
  have ht := theta_log 2 (r:=2) (by norm_num) StrongPNT
  obtain ⟨X,hX⟩ := eventually_atTop.1 (ht.bound (show (0:ℝ) < 1/100 by norm_num))
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (Real.exp 1)] with x hx hx₁
  have hx₀ := lt_of_lt_of_le (Real.exp_pos _) hx₁
  have hl := (Real.le_log_iff_exp_le hx₀).mpr hx₁
  let y := x + x / (25*(Real.log x)^2)
  have hxy : x ≤ y := le_add_of_nonneg_right (by positivity)
  have hden : 1 ≤ 25*(Real.log x)^2 := by nlinarith
  have hy : y ≤ 2*x := by
    have h : x/(25*(Real.log x)^2) ≤ x :=
      (div_le_self hx₀.le hden)
    unfold y
    linarith
  have hstep : y/(log y)^2 ≤ 2*(x/(log x)^2) := by
    rw [← mul_div_assoc]
    have hpos : 0 < log x := by linarith
    exact (div_le_div_of_nonneg_right hy (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hpos 2)
        (pow_le_pow_left₀ hpos.le (Real.log_le_log hx₀ hxy) 2))
  have bound (u : ℝ) (h₁ : 0 < u) (h₂ : X ≤ u) :
      |Chebyshev.theta u - u| ≤ (1/100)*(u/(log u)^2) := by
    simpa only [Pi.sub_apply, id_eq, norm_eq_abs,
      abs_of_nonneg (div_nonneg h₁.le (sq_nonneg (log u)))] using hX u h₂
  have hl₀ : 0 < log x := by linarith
  have hgap : 0 < x/(log x)^2 := by positivity
  have he : y = x + (x/(log x)^2)/25 := by unfold y; ring
  apply prime_theta hx₀.le hxy
  linarith only [(abs_le.mp (bound x hx₀ hx)).2,
    (abs_le.mp (bound y (hx₀.trans_le hxy) (hx.trans hxy))).1, hstep, hgap, he]

theorem above_primes : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, Nat.Prime p ∧ n < p^2 ∧
    (p:ℝ) ≤ 2*√(n:ℝ) ∧ ((p:ℝ) - √(n:ℝ))*Real.log (√(n:ℝ)) ≤ √(n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually dusart_eventually,
    ht.eventually (eventually_ge_atTop (Real.exp 1))] with n hn h₁
  let x := √(n:ℝ)
  have hx : 0 < x := lt_of_lt_of_le (Real.exp_pos _) h₁
  have hl : 1 ≤ log x := (Real.le_log_iff_exp_le hx).mpr h₁
  obtain ⟨p,hp,hxp,hpx⟩ := hn
  have hsq : (n:ℝ) < (p:ℝ)^2 := (Real.sqrt_lt (by positivity) (by positivity)).mp hxp
  have hl₀ : 0 < log x := by linarith
  have hgap : (p:ℝ) - x ≤ x/log x := by
    have h : x/(25*(log x)^2) ≤ x/log x :=
      div_le_div_of_nonneg_left hx.le hl₀ (by nlinarith)
    exact (sub_le_iff_le_add'.mpr (le_trans hpx (add_le_add_right h x)))
  refine ⟨p,hp,by exact_mod_cast hsq,?_,?_⟩
  · change (p:ℝ) ≤ 2*x
    linarith [div_le_self hx.le hl]
  · exact (mul_le_mul_of_nonneg_right hgap hl₀.le).trans_eq (div_mul_cancel₀ _ hl₀.ne')

#print axioms E732.dusart_eventually
#print axioms E732.above_primes
end E732
