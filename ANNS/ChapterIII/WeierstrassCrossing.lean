module

public import ANNS.ChapterIII.WeierstrassExtension
public import ANNS.ChapterIII.WeierstrassRelabel

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation X ι} {U : Triangulation Y κ} {f : Y → X} {B : Set ι}

variable {J : Type} {I : J → Type} {K : J → Set X} {M : Set X}

def globalLabel (κ : Type) (I : J → Type) (j : J) : κ ⊕ I j ↪ κ ⊕ (Σ j, I j) where
  toFun := Sum.map id (fun i => Sigma.mk j i)
  inj' := by
    rintro (i|i) (k|k) <;> simp

theorem globalLabel_off {j k : J} (hne : j ≠ k) (i : I j) :
    globalLabel κ I j (.inr i) ∉ range (globalLabel κ I k) := by
  rintro ⟨(l|l),he⟩
  · contradiction
  have h : (⟨k,l⟩ : Sigma I) = ⟨j,i⟩ := Sum.inr.inj he
  exact hne (congrArg Sigma.fst h).symm

theorem globalLabel_left (I : J → Type) (j : J) (w : κ → ℝ) :
    extendWeight (globalLabel κ I j) (joinWeight 1 w 0) = joinWeight 1 w 0 := by
  funext l
  rcases l with i | ⟨k,i⟩
  · exact extendWeight_apply (globalLabel κ I j) (joinWeight 1 w 0) (.inl i)
  by_cases h : k = j
  · subst k
    exact extendWeight_apply (globalLabel κ I j) (joinWeight 1 w 0) (.inr i)
  have he : Sum.inr (⟨k,i⟩ : Sigma I) ∉ range (globalLabel κ I j) := globalLabel_off h i
  rw [extendWeight_zero _ _ he]
  simp [joinWeight]

def boundaryMap (K M : Set X) (x : ↥((Subtype.val : K → X) ⁻¹' M)) : M := ⟨x.val.val,x.property⟩

theorem boundaryEmbedding (K M : Set X) : IsEmbedding (boundaryMap K M) := by
  have he : IsEmbedding (Subtype.val ∘ boundaryMap K M) := by
    change IsEmbedding ((Subtype.val : K → X) ∘
      (Subtype.val : ↥((Subtype.val : K → X) ⁻¹' M) → K))
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _) continuous_subtypeVal he

omit [TopologicalSpace X] in
theorem boundary_range (K M : Set X) :
    range (boundaryMap K M) = (Subtype.val : M → X) ⁻¹' K := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact x.val.property
  intro hy
  exact ⟨⟨⟨y.val,hy⟩,y.property⟩,Subtype.ext rfl⟩

def Trace (M K : Set X) (T : Triangulation K ι) (s : Finset ι) : Set M :=
  Subtype.val ⁻¹' ((Subtype.val : K → X) '' CWBridge.patch T s)

variable [T2Space X]

theorem replacement_at {D : Set X} (hD : IsCompact D) (hM : IsClosed M)
    (T : Triangulation D ι) (W : Triangulation M κ)
    (hfull : ∀ x : D, x.val ∈ M ↔ ∀ i, i ∉ B → (T.homeomorph x).val i = 0)
    (hface : ∀ s ∈ T.complex.faces, OnFaces W (Trace M D T s)) :
    ∃ V : Triangulation D (κ ⊕ ι),
      (∀ x : D, ∀ hx : x.val ∈ M,
        (V.homeomorph x).val = joinWeight 1 (W.homeomorph ⟨x.val,hx⟩).val 0) ∧
      (∀ x : D, (∀ i, (V.homeomorph x).val (.inr i) = 0) → x.val ∈ M) ∧
      ∀ {x y}, Shared V x y → Shared T x y := by
  have ho : OnFaces W (range (boundaryMap D M)) := by
    rw [boundary_range]
    refine ⟨hD.isClosed.preimage continuous_subtypeVal,?_⟩
    intro x y hxy hx
    let p : D := ⟨x.val,hx⟩
    obtain ⟨s,hs,hw⟩ := (T.homeomorph p).property
    obtain ⟨z,_,hz⟩ := (hface s hs).shared hxy ⟨p,hw,rfl⟩
    change y.val ∈ D
    exact hz ▸ z.property
  obtain ⟨A,_,ha⟩ := ho.induce_embedding (boundaryEmbedding D M)
  let _ := isCompact_iff_compactSpace.mp hD
  let _ : CompactSpace ↥((Subtype.val : D → X) ⁻¹' M) :=
    isCompact_iff_compactSpace.mp (hM.preimage continuous_subtypeVal).isCompact
  have h : Replacement T A Subtype.val B := by
    refine ⟨continuous_subtypeVal,Subtype.val_injective,?_,?_⟩
    · rw [Subtype.range_coe]
      exact hfull
    intro x y hxy
    have he : Shared W (boundaryMap D M x) (boundaryMap D M y) := by
      obtain ⟨s,hx,hy⟩ := hxy
      rw [ha] at hx hy
      exact ⟨s,hx,hy⟩
    obtain ⟨s,hs,hx⟩ := exists_face (T.homeomorph x.val).property
    obtain ⟨t,ht,hy⟩ := exists_face (T.homeomorph y.val).property
    obtain ⟨a,ha',hae⟩ := (hface s hs).shared he ⟨x.val,hx.1,rfl⟩
    obtain ⟨b,hb',hbe⟩ := (hface t ht).shared he.symm ⟨y.val,hy.1,rfl⟩
    have hay : a = y.val := Subtype.ext hae
    have hbx : b = x.val := Subtype.ext hbe
    have eq : s = t := Finset.Subset.antisymm (hx.mono (hbx ▸ hb')) (hy.mono (hay ▸ ha'))
    exact ⟨s,hx,eq.symm ▸ hy⟩
  obtain ⟨V,hv,he,hf⟩ := h.extend
  refine ⟨V,?_,?_,hf⟩
  · intro x hx
    have eq := he ⟨x,hx⟩
    rw [ha] at eq
    exact eq
  intro x hx
  apply (hfull x).mpr
  intro i hi
  simpa only [(hv x).upper,ite_eq_right hi] using hx i

/-- No coordinate agreement between the initial patches is required. A
single triangulation of their junctions refining every face trace suffices. -/
theorem glue_full (hl : LocallyFinite K) (hc : ∀ x, ∃ j, x ∈ K j)
    (hk : ∀ j, IsCompact (K j)) (hM : IsClosed M)
    (hi : ∀ j k, j ≠ k → K j ∩ K k ⊆ M)
    (T : ∀ j, Triangulation (K j) (I j)) (B : ∀ j, Set (I j))
    (hfull : ∀ j (x : K j), x.val ∈ M ↔
      ∀ i, i ∉ B j → ((T j).homeomorph x).val i = 0)
    (W : Triangulation M κ)
    (hface : ∀ j s, s ∈ (T j).complex.faces → OnFaces W (Trace M (K j) (T j) s)) :
    ∃ U : Triangulation X (κ ⊕ (Σ j, I j)),
      (∀ x : M, (U.homeomorph x.val).val = joinWeight 1 (W.homeomorph x).val 0) ∧
      ∀ S : Set X, (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U S := by
  choose V he hz hf using fun j => replacement_at (hk j) hM (T j) W (hfull j) (hface j)
  let c := fun j (x : K j) => extendWeight (globalLabel κ I j) ((V j).homeomorph x).val
  have lower (j : J) (x : K j) (hx : x.val ∈ M) :
      c j x = joinWeight 1 (W.homeomorph ⟨x.val,hx⟩).val 0 := by
    unfold c
    rw [he j x hx,globalLabel_left]
  have agree (j k : J) (x : K j) (y : K k) : x.val = y.val ↔ c j x = c k y := by
    by_cases h : j = k
    · subst k
      constructor
      · intro e
        rw [show x = y from Subtype.ext e]
      exact fun e => congrArg Subtype.val ((V j).homeomorph.injective
        (Subtype.ext (extendWeight_injective _ e)))
    constructor
    · intro e
      have hx : x.val ∈ M := hi j k h ⟨x.property,by rw [e]; exact y.property⟩
      have hy : y.val ∈ M := e ▸ hx
      rw [lower _ _ hx,lower _ _ hy,show (⟨x.val,hx⟩ : M) = ⟨y.val,hy⟩ from Subtype.ext e]
    intro e
    have hx : x.val ∈ M := by
      apply hz j x
      intro i
      rw [← extendWeight_apply (globalLabel κ I j) ((V j).homeomorph x).val (.inr i)]
      exact (congrFun e _).trans (extendWeight_zero _ _ (globalLabel_off h i))
    have hy : y.val ∈ M := by
      apply hz k y
      intro i
      rw [← extendWeight_apply (globalLabel κ I k) ((V k).homeomorph y).val (.inr i)]
      exact (congrFun e.symm _).trans (extendWeight_zero _ _ (globalLabel_off (Ne.symm h) i))
    rw [lower j x hx,lower k y hy] at e
    refine congrArg Subtype.val (show (⟨x.val,hx⟩ : M) = ⟨y.val,hy⟩ from ?_)
    apply W.homeomorph.injective
    apply Subtype.ext
    funext i
    simpa [joinWeight] using congrFun e (.inl i)
  obtain ⟨U,hu,hs⟩ := glue_labels hl hc (fun j => (hk j).isClosed) V (globalLabel κ I) agree
  refine ⟨U,?_,fun S hS => hs S (fun j => ⟨(hS j).closed,fun e => (hS j).shared (hf j e)⟩)⟩
  intro x
  obtain ⟨j,hj⟩ := hc x.val
  exact (hu j ⟨x.val,hj⟩).trans (lower j _ x.property)


end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
