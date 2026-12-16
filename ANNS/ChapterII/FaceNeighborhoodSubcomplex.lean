module

public import ANNS.ChapterII.FaceNeighborhoodStrong
public import ANNS.ChapterI.TriangulatedGoodCover
public import Mathlib.Topology.Homotopy.Equiv

/-! # ANNS II.3.117. Subcomplexes have a basis of open strong deformation retract neighborhoods. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}
variable {X : Type v} [TopologicalSpace X] {Z V : Set X}

def StrongRetraction.equiv (h : StrongRetraction Z V) : ContinuousMap.HomotopyEquiv Z V where
  toFun := inclusion h.subset
  invFun := h.retract
  left_inv := by rw [h.fixed]
  right_inv := ⟨h.deformation.toHomotopy⟩

variable (T : Triangulation X ι)

/-- An actual subcomplex of the given triangulation, with the specified underlying subset. -/
def IsSubcomplex (T : Triangulation X ι) (Z : Set X) : Prop :=
  ∃ L : PreAbstractSimplicialComplex ι, L.faces ⊆ T.complex.faces ∧
    ∀ x, x ∈ Z ↔ (T.homeomorph x).val ∈ realization L

theorem IsSubcomplex.closed (h : IsSubcomplex T Z) : IsClosed Z := by
  obtain ⟨L,_,e⟩ := h
  have he : Z = T.homeomorph ⁻¹' carrier T.complex L.faces := Set.ext e
  rw [he]
  exact (isClosed_carrier _).preimage T.homeomorph.continuous

theorem subcomplex_retraction (h : IsSubcomplex T Z) {U : Set X} (hu : U ∈ 𝓝ˢ Z) :
    ∃ V : Opens X, (V : Set X) ⊆ U ∧ Nonempty (StrongRetraction Z V) := by
  obtain ⟨L,_,e⟩ := h
  obtain ⟨W,hw,hz,kw⟩ := mem_nhdsSet_iff_exists.mp hu
  obtain ⟨V,hv,r⟩ := cofinal L.faces T.homeomorph (Z := Z) e W hw hz
  exact ⟨V,hv.trans kw,r⟩

theorem subcomplex_basis (h : IsSubcomplex T Z) :
    (𝓝ˢ Z).HasBasis (fun V : Opens X ↦ Nonempty (StrongRetraction Z V))
      (fun V ↦ (V : Set X)) := by
  refine ⟨fun U ↦ ⟨fun hu ↦ ?_,?_⟩⟩
  · obtain ⟨V,hv,r⟩ := subcomplex_retraction T h hu
    exact ⟨V,r,hv⟩
  · rintro ⟨V,⟨r⟩,hv⟩
    exact mem_nhdsSet_iff_exists.mpr ⟨V,V.isOpen,r.subset,hv⟩

end ANNS.ChapterII.FaceNeighborhood
