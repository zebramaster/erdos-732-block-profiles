import SeparateDef

/-! Separating secants of a one-parameter family of cubic polynomials.
    Comparing two distinct unordered pairs gives a nonconstant quadratic
    or linear polynomial in the parameter, even in characteristic two. -/

namespace E732
open Finset

namespace Secant
variable {F : Type} [Field F]

def shift (t x : F) := t * x^2 + t^2 * x^3
def quad (x y : F) := (x+y)^2 - x*y
def slope (t x y : F) := t * (x+y) + t^2 * quad x y

theorem slope_eq (t x y a s : F) (h : x ≠ y)
    (e : shift t x - shift t y = (a - s) * (x - y)) : slope t x y = a - s := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [← e]
  unfold shift slope quad
  ring

variable [DecidableEq F]

/-- The coefficients determine the two roots of a monic quadratic. -/
private theorem recover (i j u v : F) (hs : i+j = u+v) (hq : quad i j = quad u v) :
    ({i,j} : Finset F) = {u,v} := by
  unfold quad at hq
  rw [hs] at hq
  have hp : i*j = u*v := sub_right_inj.mp hq
  have eq : (i-u)*(i-v) = 0 := by linear_combination i*hs - hp
  rcases mul_eq_zero.mp eq with h | h
  · have hi := sub_eq_zero.mp h
    subst u
    rw [add_left_cancel hs]
  · have hi := sub_eq_zero.mp h
    subst v
    rw [add_comm u i] at hs
    rw [add_left_cancel hs, pair_comm]

/-- For two distinct pairs, fixing their slope difference excludes at most
    two parameters. A direct subtraction argument avoids a characteristic
    restriction on the field. -/
theorem bad_card [Fintype F] (i j u v d : F) (hne : ({i,j} : Finset F) ≠ {u,v}) :
    (univ.filter fun t : F => slope t i j - slope t u v = d).card ≤ 2 := by
  let S := univ.filter fun t : F => slope t i j - slope t u v = d
  change S.card ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    have step (t : F) (ht : t ∈ S.erase x) :
        (i+j) - (u+v) + (t+x)*(quad i j - quad u v) = 0 := by
      obtain ⟨hneq, hmem⟩ := mem_erase.mp ht
      have e := (mem_filter.mp hmem).2
      have f := (mem_filter.mp hx).2
      unfold slope at e f
      apply mul_left_cancel₀ (sub_ne_zero.mpr hneq)
      linear_combination e - f
    have small : (S.erase x).card ≤ 1 := by
      refine card_le_one.mpr fun y hy z hz => ?_
      by_contra hyz
      have q : quad i j = quad u v := by
        apply sub_eq_zero.mp
        apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
        linear_combination step y hy - step z hz
      have hsum := step y hy
      rw [q, sub_self, mul_zero, add_zero] at hsum
      exact hne (recover _ _ _ _ (sub_eq_zero.mp hsum) q)
    rw [← card_erase_add_one hx]
    omega
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
    omega

/-- Count the conflicting parameters over all ordered pairs of ordered pairs
    and all possible differences of two selected slopes. -/
theorem avoid [Fintype F] (X T : Finset F)
    (hsize : X.card^4 * T.card * 2 < Fintype.card F) :
    ∃ t : F, ∀ i ∈ X, ∀ j ∈ X, ∀ u ∈ X, ∀ v ∈ X,
      slope t i j - slope t u v ∈ T → ({i,j} : Finset F) = {u,v} := by
  let pairs := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun z =>
    ({z.1.1, z.1.2} : Finset F) ≠ {z.2.1, z.2.2})
  let bad (z : ((F × F) × (F × F)) × F) :=
    univ.filter fun t : F => slope t z.1.1.1 z.1.1.2 - slope t z.1.2.1 z.1.2.2 = z.2
  have np : pairs.card ≤ X.card^4 := by
    apply le_trans (card_filter_le _ _)
    rw [card_product, card_product]
    exact le_of_eq (by ring)
  have small : ((pairs ×ˢ T).biUnion bad).card < (univ : Finset F).card := by
    rw [card_univ]
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) hsize
    calc
      _ ≤ ∑ _z ∈ pairs ×ˢ T, (2 : ℕ) := by
        apply sum_le_sum
        intro z hz
        exact bad_card _ _ _ _ _ (mem_filter.mp (mem_product.mp hz).1).2
      _ = pairs.card * T.card * 2 := by rw [sum_const, smul_eq_mul, card_product]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ np)
  obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨t, fun i hi j hj u hu v hv hdiff => ?_⟩
  by_contra hne
  have hpair : ((i,j),(u,v)) ∈ pairs :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩, mem_product.mpr ⟨hu,hv⟩⟩, hne⟩
  exact ht (mem_biUnion.mpr ⟨(((i,j),(u,v)), slope t i j - slope t u v),
    mem_product.mpr ⟨hpair,hdiff⟩, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

end Secant

open Secant

/-- An interval of m+1 residues has a difference set covered by the interval
    and its negative. No modular wraparound estimate is required. -/
private lemma interval_differences (p m : ℕ) (hp : Nat.Prime p) (hm : m < p) :
    ∃ A T : Finset (ZMod p), A.card = m+1 ∧ T.card ≤ 2*(m+1) ∧
      ∀ a ∈ A, ∀ b ∈ A, a-b ∈ T := by
  let : Fact p.Prime := ⟨hp⟩
  let A := (range (m+1)).image (fun n : ℕ => (n : ZMod p))
  have card : A.card = m+1 := by
    unfold A
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    have hl : i < m+1 := mem_range.mp hi
    have hr : j < m+1 := mem_range.mp hj
    have eq := congrArg ZMod.val e
    simpa only [ZMod.val_natCast_of_lt (show i < p by omega),
      ZMod.val_natCast_of_lt (show j < p by omega)] using eq
  refine ⟨A, A ∪ A.image Neg.neg, card, ?_, ?_⟩
  · have small : (A.image Neg.neg).card ≤ A.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [mem_range] at hi hj
  rcases le_total j i with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨i-j,mem_range.mpr (by omega), Nat.cast_sub h⟩)
  · apply mem_union_right
    refine mem_image.mpr ⟨((j-i : ℕ) : ZMod p), ?_, ?_⟩
    · exact mem_image.mpr ⟨j-i, mem_range.mpr (by omega), rfl⟩
    · rw [Nat.cast_sub h, neg_sub]

/-- For every bounded row size M, the first floor(p/D)+1 residues are
    simultaneously usable slopes. Each row chooses its own cubic shift. -/
theorem separated_exists (M : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, Nat.Prime p → D ≤ p →
      ∃ A : Finset (ZMod p), p ≤ D * A.card ∧ Separated M A := by
  let D := 8*M^4 + 2
  have large : 1 < D := by unfold D; omega
  have pos : 0 < D := by omega
  refine ⟨D, pos, ?_⟩
  intro p hp hDp
  let : Fact p.Prime := ⟨hp⟩
  let m := p / D
  have hm : 0 < m := Nat.div_pos hDp pos
  obtain ⟨A,T,hA,hT,diff⟩ :=
    interval_differences p m hp (Nat.div_lt_self hp.pos large)
  refine ⟨A, ?_, ?_⟩
  · rw [hA]
    exact (Nat.lt_mul_div_succ p pos).le
  intro X hX
  have small : X.card^4 * T.card * 2 < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    calc
      _ ≤ M^4 * (4*m) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hX 4) (by omega))
      _ = 8*M^4*m := by ring
      _ < D*m := Nat.mul_lt_mul_of_pos_right (by unfold D; omega) hm
      _ ≤ p := Nat.mul_div_le p D
  obtain ⟨t, ht⟩ := avoid X T small
  refine ⟨shift t, ?_⟩
  rintro s i j u v hi hj hu hv hij huv ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
  apply ht i hi j hj u hu v hv
  rw [slope_eq t i j a s hij ea, slope_eq t u v b s huv eb, sub_sub_sub_cancel_right]
  exact diff a ha b hb

end E732
