import Base

/-! Profiles with a fixed minimum block size. -/

namespace E732
open Finset
noncomputable section

open scoped Classical in
def minProfiles (n k : ℕ) : Finset (List ℕ) :=
  (Hypergraph.blockSizeProfiles n).filter (fun L => ∀ i ∈ L, k ≤ i)

theorem minProfiles_subset (n k : ℕ) :
    minProfiles n k ⊆ Hypergraph.blockSizeProfiles n :=
  filter_subset _ _

end
end E732
