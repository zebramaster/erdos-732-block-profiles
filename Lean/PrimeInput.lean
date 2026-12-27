import Base

/-! A conditional passage from a short-interval prime bound to the
prime input used for the block-size construction. -/

namespace E732
open Filter Real

def NearPrimes : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, Nat.Prime p ∧ p^2 ≤ n ∧ √(n:ℝ) ≤ 2*(p:ℝ) ∧
    (√(n:ℝ) - (p:ℝ))*Real.log (√(n:ℝ)) ≤ √(n:ℝ)

end E732
