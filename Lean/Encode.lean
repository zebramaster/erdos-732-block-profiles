import Entropy

/-! Encode a sorted block-size profile by its vector of multiplicities. -/

namespace E732
open Finset

private def encode (n q : ℕ) (p : List ℕ) (j : Fin (q+n)) : ℕ :=
  p.count (j.val + 1)

private lemma profile_witness {n : ℕ} {p : List ℕ}
    (hp : p ∈ Hypergraph.blockSizeProfiles n) :
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧ H.blockSizeProfile = p := by
  classical
  unfold Hypergraph.blockSizeProfiles at hp
  obtain ⟨H, hH, eq⟩ := mem_image.mp hp
  exact ⟨H, (mem_filter.mp hH).2, eq⟩

private lemma profile_count {n : ℕ} (H : Finset (Finset (Fin n))) (k : ℕ) :
    H.blockSizeProfile.count k = (H.filter fun e => k = e.card).card := by
  rw [← Multiset.coe_count]
  unfold blockSizeProfile
  rw [Multiset.sort_eq, Multiset.count_map]
  rfl

private lemma count_outside {n q : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H.IsPairwiseBalancedDesign) (k : ℕ) (hk : ¬ (1 ≤ k ∧ k ≤ q+n)) :
    H.blockSizeProfile.count k = 0 := by
  rw [profile_count, card_eq_zero]
  refine eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨hold, eq⟩ := mem_filter.mp he
  have lower := hH.1 e hold
  have upper : e.card ≤ n := by simpa using card_le_univ e
  omega

/-- The multiplicities determine the list because it is sorted and every block
    size belongs to the encoded range. The extra q coordinates allow padding. -/
private lemma encode_inj (n q : ℕ) :
    Set.InjOn (encode n q) ↑(Hypergraph.blockSizeProfiles n) := by
  intro p hp r hr eq
  obtain ⟨H,hH,rfl⟩ := profile_witness hp
  obtain ⟨K,hK,rfl⟩ := profile_witness hr
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ => le_antisymm) (Multiset.pairwise_sort _ _)
      (Multiset.pairwise_sort _ _) (List.perm_iff_count.mpr ?_)
  intro k
  by_cases hk : 1 ≤ k ∧ k ≤ q+n
  · have h := congrFun eq (⟨k-1, by omega⟩ : Fin (q+n))
    simpa only [encode, Nat.sub_add_cancel hk.1] using h
  · rw [count_outside H hH k hk, count_outside K hK k hk]

private lemma encoded_weight {n : ℕ} (q : ℕ) (H : Finset (Finset (Fin n)))
    (hH : H.IsPairwiseBalancedDesign) (w : ℕ → ℝ) :
    (∑ j : Fin (q+n), w (j.val + 1) * (encode n q H.blockSizeProfile j : ℝ)) =
      ∑ e ∈ H, w e.card := by
  simp only [encode, profile_count, card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have lower := hH.1 e he
  have upper : e.card ≤ n := by simpa using card_le_univ e
  let k : Fin (q+n) := ⟨e.card - 1, by omega⟩
  have hk : k.val + 1 = e.card := by dsimp [k]; omega
  rw [sum_eq_single k]
  · simp [hk]
  · intro j _ hne
    have h : j.val + 1 ≠ e.card := by
      intro eq
      exact hne (Fin.ext (by omega))
    simp [h]
  · simp

/-- Apply the weighted integer-vector bound to distinct block-size profiles. -/
theorem profile_bound (n q : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w (j+1)) (B : ℝ)
    (h : ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
      (∑ e ∈ H, w e.card) ≤ B) :
    ((Hypergraph.blockSizeProfiles n).card : ℝ) ≤
      Real.exp (B + ∑ j ∈ Finset.range (q+n), -Real.log (1 - Real.exp (-w (j+1)))) := by
  classical
  let S := (Hypergraph.blockSizeProfiles n).image (encode n q)
  have card : S.card = (Hypergraph.blockSizeProfiles n).card :=
    card_image_of_injOn (encode_inj n q)
  have budget (a : Fin (q+n) → ℕ) (ha : a ∈ S) :
      (∑ j, w (j.val + 1) * (a j : ℝ)) ≤ B := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨H, hH, rfl⟩ := profile_witness hp
    rw [encoded_weight q H hH w]
    exact h H hH
  have bound := count_bound S (fun j => w (j.val + 1)) (fun j => hw _) B budget
  rw [card, Fin.sum_univ_eq_sum_range (fun j => -Real.log (1 - Real.exp (-w (j+1))))] at bound
  exact bound

end E732
