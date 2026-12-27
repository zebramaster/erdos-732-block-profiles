import Grid

namespace E732
open Finset
noncomputable section

variable {n p m L M k : ℕ}

private theorem refine_areas {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (bad : Finset V → Prop)
    (cover : ∀ S : Finset V, S.card = 2 → ∃! e, e ∈ B ∧ S ⊆ e)
    (localCover : ∀ e ∈ B, ∃ H, Covers e k M bad H) :
    ∃ H, Covers univ k M bad H := by
  classical
  choose! H hH using localCover
  refine ⟨B.biUnion H, ?_, ?_⟩
  · intro e he
    obtain ⟨b,hb,he⟩ := mem_biUnion.mp he
    exact ⟨subset_univ _, ((hH b hb).1 e he).2⟩
  intro S _ hS
  obtain ⟨b,⟨hb,hsb⟩,hu⟩ := cover S hS
  have all (e : Finset V) (he : e ∈ B.biUnion H) (hse : S ⊆ e) : e ∈ H b := by
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    have heq := hu a ⟨ha,hse.trans ((hH a ha).1 e he).1⟩
    exact heq ▸ he
  obtain ⟨hh,hn⟩ := (hH b hb).2 S hsb hS
  constructor
  · exact fun hm e he hse => hh hm e (all e he hse) hse
  intro hm
  obtain ⟨e,⟨he,hse⟩,heq⟩ := hn hm
  exact ⟨e,⟨mem_biUnion.mpr ⟨b,hb,he⟩,hse⟩,
    fun f hf => heq f ⟨all f hf.1 hf.2,hf.2⟩⟩

namespace Grid
variable [Fact p.Prime] (G : Grid n p m L)

def row (i : ZMod p) := univ.filter (fun v => G.x v = i)

def tile (X : Finset (ZMod p)) (f : ZMod p → ZMod p) (s b : ZMod p) :=
  univ.filter (fun v => G.x v ∈ X ∧ G.y v = s * G.x v + b + f (G.x v))

omit [Fact p.Prime] in
@[simp] theorem mem_row {i : ZMod p} {v : Fin n} : v ∈ G.row i ↔ G.x v = i := by
  simp [row]

@[simp] theorem mem_tile {X : Finset (ZMod p)} {f : ZMod p → ZMod p} {s b : ZMod p} {v : Fin n} :
    v ∈ G.tile X f s b ↔ G.x v ∈ X ∧ G.y v = s * G.x v + b + f (G.x v) := by
  simp [tile]

private theorem tile_inj (X : Finset (ZMod p)) (f : ZMod p → ZMod p) (s b : ZMod p) :
    Set.InjOn G.x (G.tile X f s b) := by
  intro u hu v hv h
  have hu' := (G.mem_tile.mp hu).2
  have hv' := (G.mem_tile.mp hv).2
  exact G.inj u v h (by rw [hu', hv', h])

private theorem tile_size {X : Finset (ZMod p)} (hX : X ⊆ G.rows)
    (hL : L ≤ X.card) (hM : X.card ≤ M) (f : ZMod p → ZMod p) (s b : ZMod p) :
    L ≤ (G.tile X f s b).card + 2 ∧ (G.tile X f s b).card ≤ M := by
  let T := G.tile X f s b
  have h₁ : X ⊆ T.image G.x ∪ (G.rows \ G.full) := by
    intro i hi
    by_cases hh : i ∈ G.full
    · obtain ⟨v,hx,hy⟩ := G.complete i hh (s*i+b+f i)
      exact mem_union_left _ (mem_image.mpr ⟨v,G.mem_tile.mpr (by rw [hx]; exact ⟨hi,hy⟩),hx⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hX hi,hh⟩)
  have h₂ := (card_le_card h₁).trans (card_union_le _ _)
  have h₃ : T.image G.x ⊆ X := by
    rw [image_subset_iff]
    exact fun v hv => (G.mem_tile.mp hv).1
  have hi : (T.image G.x).card = T.card := card_image_of_injOn (G.tile_inj X f s b)
  have h₄ := card_le_card h₃
  rw [hi,card_sdiff_of_subset G.sub] at h₂
  rw [hi] at h₄
  have := G.gap
  change L ≤ T.card + 2 ∧ T.card ≤ M
  omega

def Nice (A X : Finset (ZMod p)) (f : ZMod p → ZMod p) : Prop :=
  ∀ s i j u v : ZMod p,
    i ∈ X → j ∈ X → u ∈ X → v ∈ X → i ≠ j → u ≠ v →
    (∃ a ∈ A, f i - f j = (a - s) * (i - j)) →
    (∃ a ∈ A, f u - f v = (a - s) * (u - v)) →
    ({i,j} : Finset (ZMod p)) = {u,v}

private theorem tile_bad {A X : Finset (ZMod p)} {f : ZMod p → ZMod p}
    (hn : Nice A X f) (s b : ZMod p)
    (bad : Finset (Fin n) → Prop) (hb : ∀ S, S.card = 2 → bad S → G.OnSlope A S)
    (S T : Finset (Fin n)) (hs : S ⊆ G.tile X f s b) (hS : S.card = 2) (hbs : bad S)
    (ht : T ⊆ G.tile X f s b) (hT : T.card = 2) (hbt : bad T) : S = T := by
  have step (R : Finset (Fin n)) (hr : R ⊆ G.tile X f s b) (hR : R.card = 2) (hbr : bad R) :
      ∃ i ∈ X, ∃ j ∈ X, i ≠ j ∧ R.image G.x = {i,j} ∧
        ∃ a ∈ A, f i - f j = (a-s) * (i-j) := by
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hR
    have hu := hr (mem_insert_self u {v})
    have hv := hr (mem_insert_of_mem (mem_singleton_self v))
    obtain ⟨hi,h₁⟩ := G.mem_tile.mp hu
    obtain ⟨hj,h₂⟩ := G.mem_tile.mp hv
    obtain ⟨a,ha,c,hc⟩ := hb _ hR hbr
    have h₃ := hc u (by simp)
    have h₄ := hc v (by simp)
    refine ⟨G.x u,hi,G.x v,hj,fun e => huv (G.tile_inj X f s b hu hv e),
      by simp,a,ha,?_⟩
    linear_combination h₃ - h₄ - h₁ + h₂
  obtain ⟨i,hi,j,hj,hij,hs',ha⟩ := step S hs hS hbs
  obtain ⟨u,hu,v,hv,huv,ht',ha'⟩ := step T ht hT hbt
  have eq : S.image G.x = T.image G.x := hs'.trans ((hn s i j u v hi hj hu hv hij huv ha ha').trans ht'.symm)
  apply eq_of_subset_of_card_le _ (by omega)
  intro v hv
  have h : G.x v ∈ T.image G.x := eq ▸ mem_image_of_mem G.x hv
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  exact (G.tile_inj X f s b (ht hu) (hs hv) he) ▸ hu

private theorem tile_pair (X : Finset (ZMod p)) (f : ZMod p → ZMod p) (u v : Fin n)
    (hu : G.x u ∈ X) (hv : G.x v ∈ X) (hne : G.x u ≠ G.x v) :
    ∃ s b, ({u,v} : Finset (Fin n)) ⊆ G.tile X f s b ∧
      ∀ a c, ({u,v} : Finset (Fin n)) ⊆ G.tile X f a c → a = s ∧ c = b := by
  let d := G.x u - G.x v
  let z := G.y u - G.y v - (f (G.x u) - f (G.x v))
  let s := z / d
  let b := G.y u - s * G.x u - f (G.x u)
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hs : s * d = z := div_mul_cancel₀ z hd
  refine ⟨s,b,?_,?_⟩
  · rw [insert_subset_iff, singleton_subset_iff, mem_tile, mem_tile]
    refine ⟨⟨hu, by unfold b; ring⟩,hv,?_⟩
    unfold d z at hs
    unfold b
    linear_combination hs
  · intro a c h
    rw [insert_subset_iff, singleton_subset_iff, mem_tile, mem_tile] at h
    have ha : a = s := by
      apply mul_right_cancel₀ hd
      rw [hs]
      unfold d z
      linear_combination h.2.2 - h.1.2
    subst a
    exact ⟨rfl,by unfold b; linear_combination -h.1.2⟩

def areas (R : Finset (Finset (ZMod p))) (f : Finset (ZMod p) → ZMod p → ZMod p) :=
  G.rows.image G.row ∪ R.biUnion fun X =>
    univ.biUnion fun s => univ.image fun b => G.tile X (f X) s b

private theorem area_cover {R : Finset (Finset (ZMod p))}
    (hR : Covers G.rows L M (fun _ => False) R)
    (f : Finset (ZMod p) → ZMod p → ZMod p)
    (S : Finset (Fin n)) (hS : S.card = 2) : ∃! e, e ∈ G.areas R f ∧ S ⊆ e := by
  classical
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hS
  simp only [areas,mem_union,mem_image,mem_biUnion,mem_univ,true_and]
  by_cases he : G.x u = G.x v
  · refine ⟨G.row (G.x u), ⟨Or.inl ⟨_,G.inside u,rfl⟩,?_⟩,?_⟩
    · rw [insert_subset_iff, singleton_subset_iff, mem_row, mem_row]; exact ⟨rfl, he.symm⟩
    rintro e ⟨(⟨i,_,rfl⟩|⟨X,_,s,b,rfl⟩),hs⟩
    · exact congrArg G.row (G.mem_row.mp (hs (mem_insert_self _ _))).symm
    · exact False.elim (hne (G.tile_inj X (f X) s b (hs (by simp)) (hs (by simp)) he))
  have hin : ({G.x u,G.x v} : Finset (ZMod p)) ⊆ G.rows := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨G.inside _,G.inside _⟩
  obtain ⟨X,⟨hx,hx'⟩,hxu⟩ := (hR.2 _ hin (by simp [he])).2 id
  obtain ⟨s,b,hb,hbu⟩ := G.tile_pair X (f X) u v (hx' (by simp)) (hx' (by simp)) he
  refine ⟨G.tile X (f X) s b, ⟨Or.inr ⟨X,hx,s,b,rfl⟩,hb⟩,?_⟩
  rintro e ⟨(⟨i,_,rfl⟩|⟨Y,hy,a,c,rfl⟩),hs⟩
  · exact (he ((G.mem_row.mp (hs (by simp : u ∈ ({u,v}:Finset (Fin n))))).trans
      (G.mem_row.mp (hs (by simp : v ∈ ({u,v}:Finset (Fin n))))).symm)).elim
  · have hY : Y = X := by
      apply hxu
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨hy,(G.mem_tile.mp (hs (by simp))).1,(G.mem_tile.mp (hs (by simp))).1⟩
    subst Y
    obtain ⟨rfl,rfl⟩ := hbu a c hs
    rfl

theorem ready_of_separated {A : Finset (ZMod p)} (hs : GoodSizes k L M)
    (ha : Separated M A) : G.Ready A k M := by
  classical
  intro bad hb
  obtain ⟨_,hkl,_,splitRows,switch⟩ := hs
  obtain ⟨R,hR⟩ := splitRows G.rows G.enough
  have hN (X : Finset (ZMod p)) (hx : X ∈ R) : ∃ f, Nice A X f :=
    ha X (hR.1 X hx).2.2
  choose! f hf using hN
  apply refine_areas _ bad (G.area_cover hR f)
  intro e he
  simp only [areas,mem_union,mem_image,mem_biUnion,mem_univ,true_and] at he
  rcases he with ⟨i,hi,rfl⟩ | ⟨X,hx,s,b,rfl⟩
  · obtain ⟨H,hH⟩ := splitRows (G.row i) (G.row_size i hi)
    refine ⟨H,?_,?_⟩
    · intro t ht
      obtain ⟨h₁,h₂,h₃⟩ := hH.1 t ht
      exact ⟨h₁,hkl.trans h₂,h₃⟩
    intro S hsub hS
    refine ⟨?_, fun _ => (hH.2 S hsub hS).2 id⟩
    intro hbad
    obtain ⟨a,_,b,hb'⟩ := hb S hS hbad
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hS
    have hu : G.x u = i := G.mem_row.mp (hsub (by simp))
    have hv : G.x v = i := G.mem_row.mp (hsub (by simp))
    exfalso
    exact huv (G.inj u v (hu.trans hv.symm)
      (by rw [hb' u (by simp),hb' v (by simp),hu,hv]))
  · obtain ⟨h₁,h₂,h₃⟩ := hR.1 X hx
    obtain ⟨lo,hi⟩ := G.tile_size h₁ h₂ h₃ (f X) s b
    exact switch _ lo hi bad (G.tile_bad (hf X hx) s b bad hb)

end Grid
end
end E732
