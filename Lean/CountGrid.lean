import Grid
import Prescribe

/-! Counting profiles in a partially filled affine grid. Every full row
meets every candidate line. Extra points on a line can be discarded. -/

namespace E732
open Finset
noncomputable section

namespace CountGrid

private abbrev Key (m M s : ℕ) := Fin (m-M) × Fin s
private abbrev Code (m M s : ℕ) := Fin (m-M) → Fin (s+1)

variable {n p m L k M s : ℕ} {G : Grid n p m L} {A : Finset (ZMod p)}

private lemma index {V : Type} (T : Finset V) (h : s ≤ T.card) :
    ∃ f : Fin s → V, Function.Injective f ∧ ∀ i, f i ∈ T := by
  obtain ⟨e⟩ : Nonempty (Fin s ↪ ↥T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨fun i => e i, fun _ _ he => e.injective (Subtype.ext he), fun i => (e i).property⟩

private structure Supply (G : Grid n p m L) (A : Finset (ZMod p)) (M : ℕ) where
  block : Key m M A.card → Finset (Fin n)
  size : ∀ i, (block i).card = i.1.val + (M+1)
  unique : ∀ {i j} (S : Finset (Fin n)), S.card = 2 → S ⊆ block i → S ⊆ block j → i = j
  direction : ∀ i, G.OnSlope A (block i)

private lemma supply_exists [Fact p.Prime] (G : Grid n p m L) (A : Finset (ZMod p)) (M : ℕ) :
    Nonempty (Supply G A M) := by
  obtain ⟨slope,hslope,hA⟩ := index A (le_refl _)
  obtain ⟨offset,hoff,_⟩ := index G.full (show m-M ≤ G.full.card by rw [G.count]; omega)
  let line (i : Key m M A.card) :=
    univ.filter (fun v => G.y v = slope i.2 * G.x v + offset i.1)
  have hline (i : Key m M A.card) : m ≤ (line i).card := by
    have hs : G.full ⊆ (line i).image G.x := by
      intro x hx
      obtain ⟨v,hxv,hyv⟩ := G.complete x hx (slope i.2*x+offset i.1)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by rw [hxv,hyv]⟩,hxv⟩
    exact G.count.ge.trans ((card_le_card hs).trans card_image_le)
  have shrink (i : Key m M A.card) : ∃ B ⊆ line i, B.card = i.1.val + (M+1) := by
    apply exists_subset_card_eq
    exact le_trans (by have := i.1.isLt; omega) (hline i)
  choose B hsub hsize using shrink
  have equation {i : Key m M A.card} {v : Fin n} (hv : v ∈ B i) :
      G.y v = slope i.2 * G.x v + offset i.1 := (mem_filter.mp (hsub i hv)).2
  refine ⟨⟨B,hsize,?_,fun i => ⟨slope i.2,hA _,offset i.1,fun _ hv => equation hv⟩⟩⟩
  intro i j S hS hi hj
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have hxy : G.x a ≠ G.x b := by
    intro he
    apply hab
    apply G.inj a b he
    rw [equation (hi ha), equation (hi hb), he]
  have h₁ := (equation (hi ha)).symm.trans (equation (hj ha))
  have h₂ := (equation (hi hb)).symm.trans (equation (hj hb))
  have he : slope i.2 = slope j.2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination h₁ - h₂
  rw [he] at h₁
  exact Prod.ext (hoff (add_left_cancel h₁)) (hslope he)

namespace Supply

variable (P : Supply G A M)

private lemma block_inj (hM : 2 ≤ M) : Function.Injective P.block := by
  intro i j hij
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show 2 ≤ (P.block i).card by rw [P.size]; omega)
  exact P.unique S hs hS (hij ▸ hS)

private def selected (f : Code m M s) : Finset (Key m M s) :=
  univ.filter (fun i => i.2.val < (f i.1).val)

private def big (f : Code m M A.card) : Finset (Finset (Fin n)) := (selected f).image P.block

private lemma big_size {f : Code m M A.card} {e : Finset (Fin n)} (he : e ∈ P.big f) :
    M < e.card := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  rw [P.size]
  omega

/-- The excluded pairs are just those already assigned to a large block. -/
private lemma complete (hk : 2 ≤ k) (hm : k ≤ M) (ready : G.Ready A k M)
    (f : Code m M A.card) :
    ∃ D : Finset (Finset (Fin n)), D.IsPairwiseBalancedDesign ∧ P.big f ⊆ D ∧
      ∀ e ∈ D, e ∉ P.big f → k ≤ e.card ∧ e.card ≤ M := by
  let bad := fun S : Finset (Fin n) => ∃ e ∈ P.big f, S ⊆ e
  have hbad : ∀ S : Finset (Fin n), S.card = 2 → bad S → G.OnSlope A S := by
    rintro S _ ⟨e,he,hse⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨a,ha,b,hb⟩ := P.direction i
    exact ⟨a,ha,b,fun v hv => hb v (hse hv)⟩
  obtain ⟨H,hH,hcover⟩ := ready bad hbad
  refine ⟨P.big f ∪ H, ⟨?_,?_⟩, subset_union_left, ?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact (hk.trans hm).trans (P.big_size h).le
    · exact hk.trans (hH e h).2.1
  · intro S hS
    obtain ⟨havoid,hfill⟩ := hcover S (subset_univ _) hS
    by_cases hb : bad S
    · obtain ⟨e,he,hse⟩ := hb
      refine ⟨e,⟨mem_union_left _ he,hse⟩,?_⟩
      rintro t ⟨ht,hst⟩
      rcases mem_union.mp ht with ht | ht
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
        obtain ⟨j,_,rfl⟩ := mem_image.mp he
        exact congrArg P.block (P.unique S hS hst hse)
      · exact False.elim (havoid ⟨e,he,hse⟩ t ht hst)
    · obtain ⟨e,⟨he,hse⟩,huniq⟩ := hfill hb
      refine ⟨e,⟨mem_union_right _ he,hse⟩,?_⟩
      rintro t ⟨ht,hst⟩
      rcases mem_union.mp ht with ht | ht
      · exact False.elim (hb ⟨t,ht,hst⟩)
      · exact huniq t ⟨ht,hst⟩
  · intro e he hnot
    exact (hH e ((mem_union.mp he).resolve_left hnot)).2


private lemma profile_count (H : Finset (Finset (Fin n))) (t : ℕ) :
    ((H.blockSizeProfile : Multiset ℕ).filter (fun c => c = t)).card =
      (H.filter (fun e => e.card = t)).card := by
  rw [blockSizeProfile, Multiset.sort_eq, Multiset.filter_map, Multiset.card_map]
  rfl

private lemma selected_count (f : Code m M s) (i : Fin (m-M)) :
    ((selected f).filter (fun t => t.1.val + (M+1) = i.val + (M+1))).card = (f i).val := by
  let b (j : Fin (f i).val) : Fin s := ⟨j.val, by have := (f i).isLt; omega⟩
  symm
  conv_lhs => rw [← card_fin (f i).val]
  apply card_bij (fun j _ => (i, b j))
  · intro j _
    simp [selected, b]
  · intro j _ l _ h
    exact Fin.ext (congrArg (fun t : Key m M s => t.2.val) h)
  · rintro ⟨i',j⟩ ht
    simp only [selected, mem_filter, mem_univ, true_and] at ht
    have he : i' = i := Fin.ext (Nat.add_right_cancel ht.2)
    subst i'
    exact ⟨⟨j.val,ht.1⟩, mem_univ _, rfl⟩

include P in
private lemma witness (hk : 2 ≤ k) (hm : k ≤ M) (ready : G.Ready A k M)
    (f : Code m M A.card) :
    ∃ T ∈ minProfiles n k, ∀ i : Fin (m-M),
      ((T : Multiset ℕ).filter (fun t => t = i.val+(M+1))).card = (f i).val := by
  classical
  obtain ⟨D,hbal,hsub,hnew⟩ := P.complete hk hm ready f
  refine ⟨D.blockSizeProfile, ?_, ?_⟩
  · apply mem_filter.mpr
    constructor
    · unfold Hypergraph.blockSizeProfiles
      refine mem_image.mpr ⟨D,mem_filter.mpr ⟨mem_powerset.mpr ?_,hbal⟩,rfl⟩
      exact fun e _ => mem_powerset.mpr (subset_univ e)
    · intro t ht
      rw [blockSizeProfile, Multiset.mem_sort, Multiset.mem_map] at ht
      obtain ⟨e,he,rfl⟩ := ht
      by_cases hold : e ∈ P.big f
      · exact hm.trans (P.big_size hold).le
      exact (hnew e he hold).1
  intro i
  rw [profile_count]
  have he : D.filter (fun e => e.card = i.val+(M+1)) =
      (P.big f).filter (fun e => e.card = i.val+(M+1)) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨hed,hcard⟩
      refine ⟨?_,hcard⟩
      by_contra hmiss
      have := (hnew e hed hmiss).2
      omega
    exact fun h => ⟨hsub h.1,h.2⟩
  rw [he, big, filter_image, card_image_of_injective _ (P.block_inj (hk.trans hm))]
  simp_rw [P.size]
  exact selected_count f i
end Supply
end CountGrid

open CountGrid in
/-- Independently prescribe every multiplicity from 0 through |A| for
every size from M+1 through the number of complete rows. -/
theorem grid_count {n p m L k M : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (G : Grid n p m L) (hk : 2 ≤ k) (hm : k ≤ M) (ready : G.Ready A k M) :
    (A.card+1)^(m-M) ≤ (minProfiles n k).card := by
  obtain ⟨P⟩ := supply_exists G A M
  choose T hmem hcount using P.witness hk hm ready
  have hinj : Function.Injective T := by
    intro f g he
    funext i
    apply Fin.ext
    rw [← hcount f i, ← hcount g i, he]
  have sub : univ.image T ⊆ minProfiles n k :=
    image_subset_iff.mpr (fun f _ => hmem f)
  have bound := card_le_card sub
  rw [card_image_of_injective _ hinj, card_univ] at bound
  simpa [Code, Fintype.card_fun] using bound

#print axioms E732.grid_count
end
end E732
