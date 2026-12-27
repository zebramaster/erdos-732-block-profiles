import SeparateDef
open Finset
namespace E732

/-- All but at most two rows of an injectively labelled grid are complete. -/
structure Grid (n p m L : ℕ) where
  x : Fin n → ZMod p
  y : Fin n → ZMod p
  inj : ∀ u v, x u = x v → y u = y v → u = v
  rows : Finset (ZMod p)
  full : Finset (ZMod p)
  inside : ∀ v, x v ∈ rows
  row_size : ∀ i ∈ rows, L ≤ (univ.filter fun v => x v = i).card
  enough : L ≤ rows.card
  sub : full ⊆ rows
  complete : ∀ i ∈ full, ∀ j, ∃ v, x v = i ∧ y v = j
  count : full.card = m
  gap : rows.card ≤ full.card + 2

namespace Grid
variable {n p m L : ℕ} (G : Grid n p m L)
def OnSlope (A : Finset (ZMod p)) (S : Finset (Fin n)) : Prop :=
  ∃ a ∈ A, ∃ b : ZMod p, ∀ v ∈ S, G.y v = a * G.x v + b

def Ready (A : Finset (ZMod p)) (k M : ℕ) : Prop :=
  ∀ bad : Finset (Fin n) → Prop,
    (∀ S, S.card = 2 → bad S → G.OnSlope A S) →
    ∃ H, Covers univ k M bad H
end Grid
end E732
