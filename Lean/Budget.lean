import Base

/-! Two budgets for the block sizes of pairwise balanced designs.
The same ordered-pair count is used on both sides of the incidence relation. -/
namespace E732
open Finset

private lemma pair_bound {I V : Type} [DecidableEq V] (s : Finset I) (t : Finset V)
    (F : I → Finset V) (hs : ∀ i ∈ s, F i ⊆ t)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ F i, x ∈ F j → ∀ y ∈ F i, y ∈ F j → x = y) :
    (∑ i ∈ s, (((F i).card : ℝ)^2 - (F i).card)) ≤ (t.card : ℝ)^2 := by
  have hd : (s : Set I).PairwiseDisjoint (fun i => (F i).offDiag) := by
    intro i hi j hj hne
    rw [Function.onFun, disjoint_left]
    intro z hzi hzj
    obtain ⟨hxi,hyi,hxy⟩ := mem_offDiag.mp hzi
    obtain ⟨hxj,hyj,_⟩ := mem_offDiag.mp hzj
    exact hxy (hp i hi j hj hne z.1 hxi hxj z.2 hyi hyj)
  have hsub : (s.biUnion fun i => (F i).offDiag) ⊆ t ×ˢ t := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hz
    exact mem_product.mpr ⟨hs i hi hx,hs i hi hy⟩
  have hb := card_le_card hsub
  rw [card_biUnion hd, card_product] at hb
  calc
    _ = ((∑ i ∈ s, (F i).offDiag.card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, sq]
    _ ≤ _ := by rw [sq]; exact_mod_cast hb

variable {n : ℕ} {H : Finset (Finset (Fin n))}

private lemma same_block (h : H.IsPairwiseBalancedDesign)
    {e f : Finset (Fin n)} (he : e ∈ H) (hf : f ∈ H)
    {x y : Fin n} (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e)
    (hx' : x ∈ f) (hy' : y ∈ f) : e = f := by
  have hu := h.2 {x,y} (by simp [hxy])
  exact hu.unique ⟨he, insert_subset hx (singleton_subset_iff.mpr hy)⟩
    ⟨hf, insert_subset hx' (singleton_subset_iff.mpr hy')⟩

theorem square_budget (h : H.IsPairwiseBalancedDesign) :
    (∑ e ∈ H, (e.card : ℝ)^2) ≤ 2 * (n : ℝ)^2 := by
  have hb := pair_bound H univ id (fun _ _ => subset_univ _) (by
    intro e he f hf hne x hxe hxf y hye hyf
    exact Classical.byContradiction (fun hxy => hne (same_block h he hf hxy hxe hye hxf hyf)))
  simp only [id_eq,card_univ,Fintype.card_fin] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum (fun e he => ?_)
  have hc : (2:ℝ) ≤ e.card := by exact_mod_cast h.1 e he
  nlinarith

private lemma incidence_sum (L : Finset (Finset (Fin n))) :
    (∑ v : Fin n, ((L.filter fun e => v ∈ e).card:ℝ)) = ∑ e ∈ L, (e.card:ℝ) := by
  simp_rw [card_filter,Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun e _ => ?_)
  simp

private lemma incidence_bound (h : H.IsPairwiseBalancedDesign)
    (L : Finset (Finset (Fin n))) (hL : L ⊆ H) :
    (∑ e ∈ L, (e.card:ℝ)) ^ 2 ≤
      (n:ℝ) * ((L.card:ℝ)^2 + ∑ e ∈ L, (e.card:ℝ)) := by
  let F := fun v : Fin n => L.filter fun e => v ∈ e
  have hb := pair_bound univ L F (fun _ _ => filter_subset _ _) (by
    intro x _ y _ hxy e hxe hye f hxf hyf
    obtain ⟨he,hxe⟩ := mem_filter.mp hxe
    obtain ⟨hf,hxf⟩ := mem_filter.mp hxf
    exact same_block h (hL he) (hL hf) hxy hxe (mem_filter.mp hye).2 hxf (mem_filter.mp hyf).2)
  rw [sum_sub_distrib] at hb
  rw [← incidence_sum]
  have hc : (∑ v, ((F v).card:ℝ)) ^ 2 ≤ (n:ℝ) * ∑ v, ((F v).card:ℝ)^2 := by
    simpa only [card_univ,Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => ((F v).card:ℝ)))
  exact hc.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hb) (Nat.cast_nonneg n))

private lemma solve_quadratic {x n q m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hnq : n ≤ q^2) (hb : x^2 ≤ n * (m^2 + x)) : x - m*q ≤ n := by
  by_contra! h
  have hy : 0 ≤ m*q := mul_nonneg hm hq
  have hx : 0 < x := by linarith
  have hu : m*q < x-n := by linarith
  apply lt_irrefl (x^2)
  calc
    x^2 ≤ n * (m^2 + x) := hb
    _ ≤ (m*q)^2 + n*x := by nlinarith only [mul_le_mul_of_nonneg_left hnq (sq_nonneg m)]
    _ ≤ x*(m*q) + n*x := by nlinarith only [mul_le_mul_of_nonneg_right (show m*q ≤ x by linarith) hy]
    _ < x^2 := by nlinarith only [mul_lt_mul_of_pos_left hu hx]

theorem excess_budget {q : ℕ} (h : H.IsPairwiseBalancedDesign) (hq : n ≤ q^2) :
    (∑ e ∈ H, ((e.card - q : ℕ) : ℝ)) ≤ n := by
  let L := H.filter fun e => q < e.card
  have hb := incidence_bound h L (filter_subset _ _)
  have he : (∑ e ∈ H, ((e.card - q : ℕ) : ℝ)) =
      (∑ e ∈ L, (e.card:ℝ)) - L.card*(q:ℝ) := by
    calc
      _ = ∑ e ∈ L, ((e.card - q : ℕ) : ℝ) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro e he hne
        have hle : e.card ≤ q := le_of_not_gt (fun hh => hne (mem_filter.mpr ⟨he,hh⟩))
        simp [Nat.sub_eq_zero_of_le hle]
      _ = ∑ e ∈ L, ((e.card : ℝ) - q) := by
        exact sum_congr rfl (fun _ hl => Nat.cast_sub (mem_filter.mp hl).2.le)
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [he]
  exact solve_quadratic (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hq) hb

end E732
