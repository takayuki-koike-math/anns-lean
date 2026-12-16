module

public import ANNS.ChapterII.FaceNeighborhoodStageSpaces
public import ANNS.ChapterII.CechLimitImages

/-! # ANNS II.3.118. The induced group on the compact subset is complete even if restrictions have kernels. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood.Tower

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)
open Comparison.Trace
attribute [local instance] OrderedCech.has_ext
variable {F : AbSheaf X}
open FrechetCech FrechetCech.Sequence
variable (D : Tower Z) (hr : Rigid F) (a : Scalars F) (hf : a.FiniteOnContractibles)
    (q : ℕ)
variable [Trace.PointSeparated Z] (hZ : IsCompact Z)


abbrev cohomology :=
  letI := a.spaces
  Center (D.stages T hr) (D.smaller T hr) q hZ (D.cover_cofinal T hr)

def presentation (hf : a.FiniteOnContractibles) :
    StrictPresentation (D.cohomology T hr a q hZ) :=
  letI := a.spaces
  image_presentation (D.stages T hr) (D.smaller T hr) q hZ (D.cover_cofinal T hr)
    (D.frechet_stages T hr a hf) (D.separated_stages T hr a hf q) (D.finite_stages T hr a hf q)

include hf

theorem hausdorff : T2Space (D.cohomology T hr a q hZ) :=
  (D.presentation T hr a q hZ hf).separated

theorem complete :
    letI := StrictPresentation.uniform (D.cohomology T hr a q hZ)
    CompleteSpace (D.cohomology T hr a q hZ) :=
  (D.presentation T hr a q hZ hf).complete_uniform

theorem all_continuous {B : Type*} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] (f : D.cohomology T hr a q hZ →ₗ[ℂ] B) :
    Continuous f := by
  let := a.spaces
  exact center_finest _ _ q (D.frechet_stages T hr a hf)
    (D.separated_stages T hr a hf q) (D.finite_stages T hr a hf q)
    hZ (D.cover_cofinal T hr) f

end ANNS.ChapterII.FaceNeighborhood.Tower
