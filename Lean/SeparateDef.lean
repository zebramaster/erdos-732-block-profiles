import Cover
namespace E732
open Finset
def Separated {p : ℕ} (M : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ X : Finset (ZMod p), X.card ≤ M →
  ∃ f : ZMod p → ZMod p, ∀ s i j u v : ZMod p,
    i ∈ X → j ∈ X → u ∈ X → v ∈ X → i ≠ j → u ≠ v →
    (∃ a ∈ A, f i - f j = (a - s) * (i - j)) →
    (∃ a ∈ A, f u - f v = (a - s) * (u - v)) →
    ({i,j} : Finset (ZMod p)) = {u,v}
end E732
