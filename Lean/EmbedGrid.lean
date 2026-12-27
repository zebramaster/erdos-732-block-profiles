import Grid

/-! Truncate a square grid to exactly n points, while leaving at most
    two rows outside the designated family of full rows. -/

namespace E732
open Finset

private theorem grid_of_heights {p n m L : ℕ} [Fact p.Prime]
    (r : Fin (m+2) → ℕ) (hrows : m+2 ≤ p) (henough : L ≤ m+2)
    (hs : ∀ i, L ≤ r i ∧ r i ≤ p) (hfull : ∀ i : Fin m, r (i.castAdd 2) = p)
    (htot : ∑ i, r i = n) : Nonempty (Grid n p m L) := by
  obtain ⟨t⟩ : Nonempty (Fin (m+2) ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using hrows)
  let P := Σ i, Fin (r i)
  have card : Fintype.card (Fin n) = Fintype.card P := by
    simp [P, Fintype.card_sigma, htot]
  let e : Fin n ≃ P := Fintype.equivOfCardEq card
  let x (v : Fin n) := t (e v).1
  let y (v : Fin n) : ZMod p := ((e v).2.val : ZMod p)
  let rows := univ.image t
  let full := univ.image (fun i : Fin m => t (i.castAdd 2))
  have row_count : rows.card = m+2 := by
    rw [show rows = univ.image t from rfl, card_image_of_injective _ t.injective, card_univ,
      Fintype.card_fin]
  have full_count : full.card = m := by
    have inj : Function.Injective (fun i : Fin m => t (i.castAdd 2)) :=
      t.injective.comp (Fin.castAdd_injective m 2)
    unfold full
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  refine ⟨⟨x, y, ?_, rows, full, ?_, ?_, ?_, ?_, ?_, full_count, ?_⟩⟩
  · intro u v hx hy
    apply e.injective
    have first : (e u).1 = (e v).1 := t.injective hx
    have eq := congrArg ZMod.val hy
    have hu : (e u).2.val < p := (e u).2.isLt.trans_le (hs _).2
    have hv : (e v).2.val < p := (e v).2.isLt.trans_le (hs _).2
    unfold y at eq
    rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at eq
    generalize e u = U at first eq ⊢
    generalize e v = V at first eq ⊢
    rcases U with ⟨i,j⟩
    rcases V with ⟨k,l⟩
    change i = k at first
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext eq)
  · intro v
    exact mem_image.mpr ⟨(e v).1, mem_univ _, rfl⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    have bound : (univ : Finset (Fin (r j))).card ≤
        (univ.filter fun v => x v = t j).card := by
      apply card_le_card_of_injOn (fun k => e.symm ⟨j,k⟩)
      · intro k _
        simp [x]
      · exact (e.symm.injective.comp (sigma_mk_injective (i := j))).injOn
    rw [card_univ, Fintype.card_fin] at bound
    exact (hs j).1.trans bound
  · exact henough.trans row_count.ge
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨j.castAdd 2, mem_univ _, rfl⟩
  · intro i hi b
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    have hb : b.val < r (j.castAdd 2) := by rw [hfull]; exact ZMod.val_lt _
    refine ⟨e.symm ⟨j.castAdd 2, ⟨b.val, hb⟩⟩, ?_, ?_⟩
    · simp [x]
    · have eq := congrArg (fun z : P => (z.2.val : ZMod p))
        (e.apply_symm_apply ⟨j.castAdd 2, ⟨b.val, hb⟩⟩)
      exact eq.trans (ZMod.natCast_zmod_val b)
  · rw [row_count, full_count]

/-- Use n / p - 1 full rows. Split p + n % p as evenly as possible
    between the two remaining rows, so both have at least L points. -/
theorem grid_exists {p n L : ℕ} [Fact p.Prime] (hl : 2 ≤ L) (hn : n < p^2)
    (hL : L + 1 ≤ n / p) (hp : 2 * L ≤ p) : Nonempty (Grid n p (n / p - 1) L) := by
  let m := n / p - 1
  let u := (p + n % p) / 2
  let v := (p + n % p) - u
  let r (i : Fin (m+2)) := if i.val < m then p else if i.val = m then u else v
  have hpos : 0 < p := by omega
  have hsmall : n / p < p := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [sq] using hn)
  have hrem := Nat.mod_lt n hpos
  have hu : L ≤ u ∧ u ≤ p := by unfold u; omega
  have hv : L ≤ v ∧ v ≤ p := by unfold v u; omega
  have hrow (i : Fin (m+2)) : L ≤ r i ∧ r i ≤ p := by
    unfold r
    split_ifs <;> omega
  have complete (i : Fin m) : r (i.castAdd 2) = p := by simp [r, i.isLt]
  refine grid_of_heights (m := m) r (by omega) (by omega) hrow complete ?_
  have firstRows : (∑ i : Fin m, r i.castSucc.castSucc) = m * p := by
    have eq (i : Fin m) : r i.castSucc.castSucc = p := by simp [r, i.isLt]
    simp [eq]
  have a : r (Fin.last m).castSucc = u := by simp [r]
  have b : r (Fin.last (m+1)) = v := by simp [r]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, firstRows, a, b]
  have he : m + 1 = n / p := by unfold m; omega
  have htot := Nat.div_add_mod' n p
  rw [← he, Nat.add_mul, one_mul] at htot
  unfold v u
  omega

end E732
