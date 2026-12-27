/-
Definitions adapted from FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean,
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
Standalone extract with imports replaced by Mathlib.
-/
import Mathlib
namespace Finset
variable {V : Type}
def IsPairwiseBalancedDesign (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
    ∀ S : Finset V, S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e
def blockSizeProfile (H : Finset (Finset V)) : List ℕ :=
  (H.val.map Finset.card).sort (· ≤ ·)
end Finset

namespace Hypergraph
open scoped Classical in
noncomputable def blockSizeProfiles (n : ℕ) : Finset (List ℕ) :=
  (((Finset.univ : Finset (Fin n)).powerset.powerset).filter
    Finset.IsPairwiseBalancedDesign).image Finset.blockSizeProfile
end Hypergraph

