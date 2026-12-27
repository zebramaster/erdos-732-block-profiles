import Cover

/-! Partial affine planes and a decomposition with one optional omitted pair.
We keep k complete nonzero columns and k complete rows outside the zero
column. Further points may be added arbitrarily outside the zero column.
An exceptional pair is placed in the zero column, which is not a block. -/
namespace E732
open Finset
namespace Switch

private def threshold (k : ℕ) : ℕ := (4*k+3)*(4*k)+2

private lemma threshold_ge (k : ℕ) : k ≤ threshold k := by
  unfold threshold
  nlinarith

private lemma field_order {k n : ℕ} (hk : 2 ≤ k) (hn : threshold k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ 2*k*p+2 ≤ n ∧ n ≤ (p-1)*p ∧ p < n := by
  unfold threshold at hn
  have h4 : 0 < 4*k := by omega
  let a := (n-2)/(4*k)
  have ha : 4*k+3 ≤ a := (Nat.le_div_iff_mul_le h4).mpr (by omega)
  obtain ⟨p, hp, hap, hpa⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hm : a*(4*k) ≤ n-2 := Nat.div_mul_le_self _ _
  have hl : 2*k*p+2 ≤ n := by
    nlinarith only [show n-2+2 = n by omega, hm, Nat.mul_le_mul_left k hpa]
  have hu : n-2 < 4*k*p :=
    (Nat.lt_mul_div_succ (n-2) h4).trans_le (Nat.mul_le_mul_left _ hap)
  have hhi : (4*k+2)*p ≤ (p-1)*p := Nat.mul_le_mul_right _ (by omega)
  have he : n-2+2 = n := by omega
  exact ⟨p,hp,by omega,hl,by nlinarith,by nlinarith⟩

variable {V : Type}

private lemma label {W : Type} [DecidableEq W] [Zero W] (X : Finset V) (Y : Finset W)
    (h : X.card = Y.card) : ∃ f : V → W, Set.InjOn f X ∧ X.image f = Y := by
  classical
  let e := equivOfCardEq h
  let f := fun v => if hv : v ∈ X then (e ⟨v,hv⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro u hu v hv he
    have hh : (e ⟨u,hu⟩).val = (e ⟨v,hv⟩).val := by
      simpa only [f, dif_pos (show u ∈ X from hu), dif_pos (show v ∈ X from hv)] using he
    exact congrArg Subtype.val (e.injective (Subtype.ext hh))
  · ext y
    constructor
    · intro hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      simpa only [f, dif_pos hv] using (e ⟨v,hv⟩).property
    · intro hy
      obtain ⟨v,hv⟩ := e.surjective ⟨y,hy⟩
      exact mem_image.mpr ⟨v.val,v.property,by simp only [f,dif_pos v.property,Subtype.coe_eta,hv]⟩

variable {p k : ℕ} [Fact p.Prime]

private lemma assign (X R : Finset V) (hR : R ⊆ X) (hr : R.card ≤ 2)
    (hkp : k < p) (hl : 2*k*p+2 ≤ X.card) (hu : X.card ≤ (p-1)*p) :
    ∃ (f : V → ZMod p × ZMod p) (C : Finset (ZMod p)),
      Set.InjOn f X ∧ (∀ v ∈ X, (f v).1 = 0 ↔ v ∈ R) ∧ C.card = k ∧
      (∀ x ∈ C, ∀ y, (x,y) ∈ X.image f) ∧
      (∀ x ≠ 0, ∀ y ∈ C, (x,y) ∈ X.image f) := by
  classical
  let A := (univ : Finset (ZMod p)).erase 0
  have hA : A.card = p-1 := by simp [A,card_erase_of_mem,ZMod.card]
  obtain ⟨C,hC,hk⟩ := exists_subset_card_eq (show k ≤ A.card by omega)
  let B := (C ×ˢ (univ : Finset (ZMod p))) ∪ (A ×ˢ C)
  have hB : B ⊆ A ×ˢ univ := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact mem_product.mpr ⟨hC (mem_product.mp h).1,mem_univ _⟩
    · exact mem_product.mpr ⟨(mem_product.mp h).1,mem_univ _⟩
  have hb : B.card ≤ (X \ R).card := by
    rw [card_sdiff_of_subset hR]
    refine (card_union_le _ _).trans ?_
    rw [card_product,card_product,hk,hA,card_univ,ZMod.card]
    nlinarith [show X.card - R.card + R.card = X.card by omega, Nat.mul_le_mul_right k (Nat.sub_le p 1)]
  have hhi : (X \ R).card ≤ (A ×ˢ (univ : Finset (ZMod p))).card := by
    rw [card_product,hA,card_univ,ZMod.card,card_sdiff_of_subset hR]
    omega
  obtain ⟨Y,hBY,hY,hcard⟩ := exists_subsuperset_card_eq hB hb hhi
  obtain ⟨g,hg,hgY⟩ := label (X \ R) Y hcard.symm
  obtain ⟨Z,_,hZ⟩ := exists_subset_card_eq
    (show R.card ≤ (univ : Finset (ZMod p)).card by
      rw [card_univ,ZMod.card]
      exact hr.trans (Fact.out (p := p.Prime)).two_le)
  obtain ⟨u,hu',_⟩ := label R Z hZ.symm
  let f := fun v => if v ∈ R then ((0:ZMod p),u v) else g v
  have hf (v : V) (hv : v ∈ X) : (f v).1 = 0 ↔ v ∈ R := by
    by_cases hv' : v ∈ R
    · simp [f,hv']
    have hy : g v ∈ Y := hgY ▸ mem_image_of_mem g (mem_sdiff.mpr ⟨hv,hv'⟩)
    have hv0 := (mem_erase.mp (mem_product.mp (hY hy)).1).1
    simp [f,hv',hv0]
  have hinj : Set.InjOn f X := by
    intro a ha b ha' h
    have hiff : a ∈ R ↔ b ∈ R := by rw [← hf a ha, ← hf b ha',h]
    by_cases haR : a ∈ R
    · have hbR := hiff.mp haR
      exact hu' haR hbR (by simpa [f,haR,hbR] using h)
    · have hbR := hiff.not.mp haR
      exact hg (mem_sdiff.mpr ⟨ha,haR⟩) (mem_sdiff.mpr ⟨ha',hbR⟩) (by simpa [f,haR,hbR] using h)
  have hh : B ⊆ X.image f := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (show z ∈ (X \ R).image g by rw [hgY]; exact hBY hz)
    exact mem_image.mpr ⟨v,(mem_sdiff.mp hv).1,if_neg (mem_sdiff.mp hv).2⟩
  exact ⟨f,C,hinj,hf,hk,
    fun _ hx _ => hh (mem_union_left _ (mem_product.mpr ⟨hx,mem_univ _⟩)),
    fun _ hx _ hy => hh (mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,hy⟩))⟩

private abbrev Key (p : ℕ) := ZMod p ⊕ (ZMod p × ZMod p)

private def onLine (i : Key p) (u : ZMod p × ZMod p) : Prop :=
  match i with
  | .inl c => u.1 = c
  | .inr z => u.2 = z.1 * u.1 + z.2

private def param (i : Key p) (x : ZMod p) : ZMod p × ZMod p :=
  match i with
  | .inl c => (c,x)
  | .inr z => (x,z.1*x + z.2)

private lemma unique_line (u v : ZMod p × ZMod p) (hne : u ≠ v) :
    ∃! i : Key p, onLine i u ∧ onLine i v := by
  by_cases hx : u.1 = v.1
  · refine ⟨.inl v.1, ⟨hx,rfl⟩,?_⟩
    rintro (c|z) ⟨hu,hv⟩
    · exact congrArg Sum.inl (show v.1 = c from hv).symm
    · change u.2 = z.1 * u.1 + z.2 at hu
      change v.2 = z.1 * v.1 + z.2 at hv
      rw [hx, ← hv] at hu
      exact (hne (Prod.ext hx hu)).elim
  let a := (u.2-v.2)/(u.1-v.1)
  let b := u.2-a*u.1
  have ha : a * (u.1-v.1) = u.2-v.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have hu : u.2 = a*u.1+b := by unfold b; ring
  have hv : v.2 = a*v.1+b := by unfold b; linear_combination ha
  refine ⟨.inr (a,b),⟨hu,hv⟩,?_⟩
  rintro (c|⟨d,e⟩) ⟨h₁,h₂⟩
  · exact (hx ((show u.1 = c from h₁).trans (show v.1 = c from h₂).symm)).elim
  · change u.2 = d*u.1+e at h₁
    change v.2 = d*v.1+e at h₂
    have hd : d = a := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
      rw [ha]
      linear_combination -h₁ + h₂
    rw [hd] at h₁ ⊢
    rw [add_left_cancel (h₁.symm.trans hu)]

private lemma plane_cover (X R : Finset V) (bad : Finset V → Prop)
    (hb : ∀ S : Finset V, S ⊆ X → S.card = 2 → (bad S ↔ S ⊆ R))
    (f : V → ZMod p × ZMod p) (C : Finset (ZMod p))
    (hinj : Set.InjOn f X) (hzero : ∀ v ∈ X, (f v).1 = 0 ↔ v ∈ R) (hC : C.card = k)
    (hcol : ∀ x ∈ C, ∀ y, (x,y) ∈ X.image f)
    (hrow : ∀ x ≠ 0, ∀ y ∈ C, (x,y) ∈ X.image f) :
    ∃ H, Covers X k p bad H := by
  classical
  let B := fun i : Key p => X.filter fun v => onLine i (f v)
  let I := (univ : Finset (Key p)).erase (.inl 0)
  have hI (i : Key p) : i ∈ I ↔ i ≠ .inl 0 := by simp [I]
  have hU (i : Key p) : (B i).image f ⊆ univ.image (param i) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have h := (mem_filter.mp hv).2
    cases i with
    | inl c => exact mem_image.mpr ⟨(f v).2,mem_univ _,Prod.ext (Eq.symm h) rfl⟩
    | inr w => exact mem_image.mpr ⟨(f v).1,mem_univ _,Prod.ext rfl (Eq.symm h)⟩
  have hD (i : Key p) (hi : i ∈ I) : C.image (param i) ⊆ (B i).image f := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hf : param i x ∈ X.image f := by
      cases i with
      | inl c => exact hrow c (fun h => (hI _).mp hi (congrArg Sum.inl h)) x hx
      | inr w => exact hcol x hx _
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hf
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,?_⟩,hv'⟩
    rw [hv']
    cases i <;> rfl
  refine ⟨I.image B,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hsub : B i ⊆ X := filter_subset _ _
    have hcard := card_image_of_injOn (s := B i) (hinj.mono (show (B i:Set V) ⊆ X from hsub))
    have hpar : Function.Injective (param i) := by
      cases i with
      | inl c => exact fun _ _ h => congrArg Prod.snd h
      | inr w => exact fun _ _ h => congrArg Prod.fst h
    have hlo := card_le_card (hD i hi)
    have hhi := card_le_card (hU i)
    rw [card_image_of_injective _ hpar,hC,hcard] at hlo
    rw [hcard,card_image_of_injective _ hpar,card_univ,ZMod.card] at hhi
    exact ⟨hsub,hlo,hhi⟩
  intro S hS hs
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hs
  have hx := hS (mem_insert_self _ _)
  have hy := hS (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨i,⟨hi,hj⟩,hu⟩ := unique_line (f x) (f y) (fun h => hxy (hinj hx hy h))
  have hindex (l : Key p) (hl : ({x,y} : Finset V) ⊆ B l) : l = i :=
    hu _ ⟨(mem_filter.mp (hl (mem_insert_self _ _))).2,
      (mem_filter.mp (hl (mem_insert_of_mem (mem_singleton_self _)))).2⟩
  have hex : ({x,y} : Finset V) ⊆ B i :=
    insert_subset (mem_filter.mpr ⟨hx,hi⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hj⟩))
  have heq : bad {x,y} ↔ i = .inl 0 := by
    rw [hb _ hS hs]
    constructor
    · intro h
      exact (hu (.inl 0) ⟨(hzero x hx).mpr (h (mem_insert_self _ _)),
        (hzero y hy).mpr (h (mem_insert_of_mem (mem_singleton_self _)))⟩).symm
    · rintro rfl
      exact insert_subset ((hzero x hx).mp hi) (singleton_subset_iff.mpr ((hzero y hy).mp hj))
  constructor
  · intro hbad e he hsub
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    exact (hI _).mp hl ((hindex l hsub).trans (heq.mp hbad))
  · intro hgood
    refine ⟨B i, ⟨mem_image_of_mem B ((hI _).mpr (heq.not.mp hgood)),hex⟩,?_⟩
    rintro e ⟨he,hsub⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp he
    exact congrArg B (hindex l hsub)

private lemma split_once (X : Finset V) (hk : 2 ≤ k) (hn : threshold k ≤ X.card)
    (bad : Finset V → Prop)
    (hb : ∀ S T : Finset V, S ⊆ X → S.card = 2 → bad S → T ⊆ X → T.card = 2 → bad T → S = T) :
    ∃ (r : ℕ) (H : Finset (Finset V)), r < X.card ∧ Covers X k r bad H := by
  classical
  have hR : ∃ R ⊆ X, R.card ≤ 2 ∧
      ∀ S : Finset V, S ⊆ X → S.card = 2 → (bad S ↔ S ⊆ R) := by
    by_cases ht : ∃ T ⊆ X, T.card = 2 ∧ bad T
    · obtain ⟨T,hT,hc,hbad⟩ := ht
      refine ⟨T,hT,hc.le,?_⟩
      intro S hS hs
      constructor
      · exact fun h => (hb S T hS hs h hT hc hbad).le
      · intro h
        rw [eq_of_subset_of_card_le h (hc.trans hs.symm).le]
        exact hbad
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      intro S hS hs
      exact iff_of_false (fun h => ht ⟨S,hS,hs,h⟩)
        (fun h => by have hc := card_le_card h; simp [hs] at hc)
  obtain ⟨R,hRX,hc,heq⟩ := hR
  obtain ⟨r,hr,hkr,hl,hu,hrt⟩ := field_order hk hn
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨f,C,hf,hzero,hC,hcol,hrow⟩ := assign X R hRX hc hkr hl hu
  obtain ⟨H,hH⟩ := plane_cover X R bad heq f C hf hzero hC hcol hrow
  exact ⟨r,H,hrt,hH⟩

private lemma refine_blocks {X : Finset V} {L M r : ℕ} {H : Finset (Finset V)}
    (hH : Covers X L r (fun _ => False) H)
    (h : ∀ e ∈ H, ∃ J, Covers e L M (fun _ => False) J) :
    ∃ D, Covers X L M (fun _ => False) D := by
  classical
  choose! J hJ using h
  refine ⟨H.biUnion J,?_,?_⟩
  · intro t ht
    obtain ⟨e,he,ht⟩ := mem_biUnion.mp ht
    obtain ⟨hte,hsize⟩ := (hJ e he).1 t ht
    exact ⟨hte.trans (hH.1 e he).1,hsize⟩
  intro S hS hs
  refine ⟨False.elim,fun _ => ?_⟩
  obtain ⟨e,⟨he,hse⟩,hu⟩ := (hH.2 S hS hs).2 id
  obtain ⟨t,⟨ht,hst⟩,hv⟩ := ((hJ e he).2 S hse hs).2 id
  refine ⟨t,⟨mem_biUnion.mpr ⟨e,he,ht⟩,hst⟩,?_⟩
  rintro u ⟨hu',hsu⟩
  obtain ⟨l,hl,hul⟩ := mem_biUnion.mp hu'
  have hle := hu l ⟨hl, hsu.trans ((hJ l hl).1 u hul).1⟩
  subst l
  exact hv u ⟨hul,hsu⟩

/-- Refine large blocks recursively until all have size at most the
fixed threshold for applying the affine construction. -/
private lemma bounded_cover {L : ℕ} (hL : 2 ≤ L) (X : Finset V) (hx : L ≤ X.card) :
    ∃ H, Covers X L (threshold L) (fun _ => False) H := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hsmall : X.card ≤ threshold L
    · refine ⟨{X},?_,?_⟩
      · intro e he
        rw [mem_singleton.mp he]
        exact ⟨Subset.rfl,hx,hsmall⟩
      · intro S hS _
        exact ⟨False.elim,fun _ => ⟨X,⟨mem_singleton_self _,hS⟩,fun _ h => mem_singleton.mp h.1⟩⟩
    obtain ⟨r,H,hr,hH⟩ := split_once X hL (le_of_not_ge hsmall) (fun _ => False)
      (fun _ _ _ _ h => False.elim h)
    apply refine_blocks hH
    intro e he
    obtain ⟨hes,hel,her⟩ := hH.1 _ he
    exact ih e ⟨hes,fun h => (her.trans_lt hr).not_ge (card_le_card h)⟩ hel

end Switch

open Switch in
/-- An unrestricted decomposition with fixed bounds and a local
decomposition with at most one excluded pair. -/
theorem good_sizes {k : ℕ} (hk : 2 ≤ k) : ∃ L M, GoodSizes k L M := by
  let L := threshold k + 2
  have hL : k ≤ L := (threshold_ge k).trans (Nat.le_add_right _ _)
  refine ⟨L,threshold L,hk,hL,threshold_ge L,fun X => bounded_cover (hk.trans hL) X,?_⟩
  intro V X hx hX bad hb
  obtain ⟨r,H,hr,hH⟩ := split_once X hk (by unfold L at hx; omega) bad hb
  refine ⟨H,?_,hH.2⟩
  intro e he
  obtain ⟨hes,hel,her⟩ := hH.1 e he
  exact ⟨hes,hel,her.trans (hr.le.trans hX)⟩

end E732
