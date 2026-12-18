module

public import ANNS.ChapterIII.HomologyOfGoodCover
public import ANNS.ChapterIII.AnalyticTriangulation
public import ANNS.ChapterII.FaceNeighborhoodLines

/-! # ANNS III.2.56. Strong deformation retractions, flat extension and finite generation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open SimplicialStars ChapterII.FaceNeighborhood ChapterII.Transition.FlatClass.Extension
open scoped ANNS.CousinData.Flat

variable {X : Type} [TopologicalSpace X] {S : Set X} {Z : Fin m → Set X}

def Neighborhoods {Y : Type} [TopologicalSpace Y] (C : Set Y) : Prop :=
  ∀ W ∈ 𝓝ˢ C, ∃ N : Opens Y, (N : Set Y) ⊆ W ∧
    Nonempty (StrongRetraction C N) ∧
    UniqueOn (X := TopCat.of Y) C N Circle ℂ ∧ UniqueOn (X := TopCat.of Y) C N ℂˣ ℂ ∧
    ∀ G : Subgroup ℂˣ, UniqueOn (X := TopCat.of Y) C N G ℂ

theorem remark_2_56 (h : Triangulates S Z) :
    Triangulable S ∧
    (∀ j, Neighborhoods ((Subtype.val : S → X) ⁻¹' Z j)) ∧
    (IsCompact S → ∀ q, Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology S q)) := by
  obtain ⟨c,t,T,_,_,_,_,_,_,_,K,_,he⟩ := h
  refine ⟨⟨_,⟨K⟩⟩,fun j W hw ↦ ?_,fun hS ↦ ?_⟩
  · exact example_3_117_cofinal (X := TopCat.of S) K (he j) hw
  let := isCompact_iff_compactSpace.mp hS
  exact FiniteHomology.triangulated K

theorem compact_homology (lo : RealTriangulation)
    (h : IsComplexManifold R) (hn : PureDim R n) (ha : AnalyticSubset R A) (hc : IsCompact A)
    (q : ℕ) : Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) :=
  (remark_2_56 (ambient_triangulation lo h hn ha (Z := fun _ : Fin 0 ↦ A)
    (fun _ ↦ ha) (fun _ ↦ Subset.rfl))).2.2 hc q

theorem analytic_pair (lo : RealTriangulation)
    (h : IsComplexManifold R) (hn : PureDim R n) (ha : AnalyticSubset R A)
    {C : Set (vanishing R A).base}
    (hb : AnalyticSubset (vanishing R A).object C) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) :=
  (remark_2_56 (theorem_2_55 lo h hn ha (B := fun _ : Fin 1 ↦ C)
    (fun _ ↦ hb))).2.1 0

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
