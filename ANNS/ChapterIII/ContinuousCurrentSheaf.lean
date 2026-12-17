module

public import ANNS.ChapterI.BundleCoverGluing
public import ANNS.ChapterI.AdaptedBundleCover
public import ANNS.ChapterIII.DolbeaultSheaf

/-! # ANNS III.2.18. The strong dual of compactly supported test sections is a sheaf. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Bundle SmoothBundle
open scoped Bundle TensorProduct ComplexConjugate
namespace Currents

variable {A : Atlas X} {r s p q : ℕ}

open ANNS.BundleOpenCurrent

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D X]
    {B : X → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (H r) B)]
    [FiberBundle (H r) B] [VectorBundle ℂ (H r) B]
    (C : CoordinateCover (E := D) (r := r) B)

def presheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of X) where
  obj U := ModuleCat.of ℂ (Current C U.unop)
  map i := ModuleCat.ofHom (restriction C _ _ i.unop.le).toLinearMap
  map_id _ := by
    ext T f
    rfl
  map_comp _ _ := by
    ext T f
    rfl

variable [IsManifold 𝓘(ℝ,D) ∞ X] [FiniteDimensional ℝ D] [SigmaCompactSpace X] [T2Space X]

theorem isSheaf : (presheaf C).IsSheaf := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι U T hT
  exact ANNS.BundleCoverCurrents.exists_unique_gluing C U T hT

def sheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X) :=
  ⟨presheaf C,isSheaf C⟩

def cover (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D X]
    [IsManifold 𝓘(ℝ,D) ∞ X] [FiniteDimensional ℝ D] (r : ℕ)
    (B : X → Type) [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (H r) B)]
    [FiberBundle (H r) B] [VectorBundle ℂ (H r) B] :
    CoordinateCover (E := D) (r := r) B := by
  let c := Classical.choice (nonempty_adaptedCenters (E := D) (H r) B)
  let a := c.modelCover
  exact {
    Index := a.Index
    countable := a.countable
    chart := a.chart
    chart_smooth := a.chart_smooth
    trivialization := a.trivialization
    trivialization_mem := a.trivialization_mem
    source_subset := a.source_subset
    covers := a.covers
    compact := a.compact
    compact_locally := a.compact_locally }

end Currents


end ANNS.ChapterIII.ComplexGeometry
