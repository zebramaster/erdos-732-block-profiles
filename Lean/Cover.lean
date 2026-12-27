import Base

namespace E732
open Finset

/-- Partition pairs outside the excluded family into cliques. -/
def Covers {V : Type} (X : Finset V) (k M : ℕ) (bad : Finset V → Prop)
    (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, e ⊆ X ∧ k ≤ e.card ∧ e.card ≤ M) ∧
  (∀ S : Finset V, S ⊆ X → S.card = 2 →
    (bad S → ∀ e ∈ H, ¬ S ⊆ e) ∧ (¬ bad S → ∃! e, e ∈ H ∧ S ⊆ e))

def GoodSizes (k L M : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ L ∧ L ≤ M ∧
  (∀ {V : Type} (X : Finset V), L ≤ X.card →
    ∃ H, Covers X L M (fun _ => False) H) ∧
  (∀ {V : Type} (X : Finset V), L ≤ X.card + 2 → X.card ≤ M →
    ∀ bad : Finset V → Prop,
    (∀ S T : Finset V, S ⊆ X → S.card = 2 → bad S → T ⊆ X → T.card = 2 → bad T → S = T) →
    ∃ H, Covers X k M bad H)
end E732
