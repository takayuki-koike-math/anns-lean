module

public import ANNS.ChapterIII.WeierstrassCrossing
public import ANNS.ChapterIII.PanelFiniteness
public import ANNS.ChapterIII.OpenMarked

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

open CWBridge
variable [T2Space X] {J : Type} {I : J → Type} {K : J → Set X} {M : Set X}

/-- Barycentric subdivision makes any subcomplex full. -/
theorem subdivision_full {A : Set X} {V : Triangulation X (Finset ι)}
    (h : OnFaces T A) (hv : Nested.Subdivides T V) :
    ∀ x, x ∈ A ↔ ∀ i, i ∉ {s | patch T s ⊆ A} → (V.homeomorph x).val i = 0 := by
  intro x
  have he := Set.ext_iff.mp (hv.part h) x
  constructor
  · intro hx i hi
    obtain ⟨_,_,hw⟩ := (V.homeomorph x).property
    exact le_antisymm (not_lt.mp fun hp => (he.mpr ⟨i,hi,hp⟩) hx) (hw.1 i)
  intro hz
  by_contra hn
  obtain ⟨i,hi,hp⟩ := he.mp hn
  exact hp.ne' (hz i hi)

theorem glue_subdivision (hl : LocallyFinite K) (hc : ∀ x, ∃ j, x ∈ K j)
    (hk : ∀ j, IsCompact (K j)) (hM : IsClosed M)
    (hi : ∀ j k, j ≠ k → K j ∩ K k ⊆ M)
    (T : ∀ j, Triangulation (K j) (I j))
    (ht : ∀ j, OnFaces (T j) (Subtype.val ⁻¹' M))
    (V : ∀ j, Triangulation (K j) (Finset (I j))) (hv : ∀ j, Nested.Subdivides (T j) (V j))
    (W : Triangulation M κ)
    (hface : ∀ j s, s ∈ (V j).complex.faces → OnFaces W (Trace M (K j) (V j) s)) :
    ∃ U : Triangulation X (κ ⊕ (Σ j, Finset (I j))),
      (∀ x : M, (U.homeomorph x.val).val = joinWeight 1 (W.homeomorph x).val 0) ∧
      ∀ S : Set X, (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U S := by
  let B := fun j => {s | patch (T j) s ⊆ Subtype.val ⁻¹' M}
  have full (j : J) (x : K j) :
      x.val ∈ M ↔ ∀ i, i ∉ B j → ((V j).homeomorph x).val i = 0 := by
    exact subdivision_full (ht j) (hv j) x
  obtain ⟨U,hu,hs⟩ := glue_full hl hc hk hM hi V B full W hface
  exact ⟨U,hu,fun S hS => hs S (fun j =>
    ⟨(hS j).closed,fun e => (hS j).shared ((hv j).shared e)⟩)⟩

/-- Only compact traces on the junction set have to be triangulated
simultaneously. Their number is locally finite even for an infinite cover. -/
theorem junction_reduction (hl : LocallyFinite K) (hc : ∀ x, ∃ j, x ∈ K j)
    (hk : ∀ j, IsCompact (K j)) (hM : IsClosed M)
    (hi : ∀ j k, j ≠ k → K j ∩ K k ⊆ M)
    (T : ∀ j, Triangulation (K j) (I j))
    (ht : ∀ j, OnFaces (T j) (Subtype.val ⁻¹' M)) :
    ∃ (P : Type) (L : P → Set M), LocallyFinite L ∧ (∀ p, IsCompact (L p)) ∧
      ∀ (κ : Type) (W : Triangulation M κ), (∀ p, OnFaces W (L p)) →
        ∃ U : Triangulation X (κ ⊕ (Σ j, Finset (I j))),
          (∀ x : M, (U.homeomorph x.val).val = joinWeight 1 (W.homeomorph x).val 0) ∧
          ∀ S : Set X, (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U S := by
  choose V hv using fun j => Nested.subdivision (T j)
  let P := Σ j, (V j).complex.faces
  let L := fun p : P => Trace M _ (V p.1) p.2.val
  let _ : ∀ j, CompactSpace ↥(K j) := fun j => isCompact_iff_compactSpace.mp (hk j)
  let _ : ∀ j, Finite (V j).complex.faces := fun j => (V j).finite_faces
  refine ⟨P,L,?_,?_,fun κ W hW => glue_subdivision hl hc hk hM hi T ht V hv W
    (fun j s hs => hW ⟨j,⟨s,hs⟩⟩)⟩
  · refine PanelGluing.finite_over (J := fun j => ↥(V j).complex.faces) (V := L)
      (hl.preimage_continuous (show Continuous (Subtype.val : M → X) from continuous_subtypeVal)) ?_
    rintro p y ⟨x,_,he⟩
    change y.val ∈ K p.1
    exact he ▸ x.property
  intro p
  have he : IsCompact (patch (V p.1) p.2.val) := (patch_mark _ _).closed.isCompact
  exact hM.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (he.image continuous_subtypeVal)


end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
