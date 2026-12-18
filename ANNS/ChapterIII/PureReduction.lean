module

public import ANNS.ChapterIII.DimensionExamples

/-! # ANNS III.2.49. Uniform dimensions under isomorphism and reduction -/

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

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

theorem pull_dim (e : R ≅ T) (h : PureDim T n) : PureDim R n := fun p ↦
  (h (e.hom.val.base p)).ofIsoAt e.symm
    (congrArg (fun f : R ⟶ R ↦ f.val.base p) e.hom_inv_id)

theorem pure_of_smooth_reduction (hp : Nonempty R.space) (h : PureDim (Reduction.object R) n) :
    Pure R n := by
  obtain ⟨p⟩ := hp
  exact (reduction_pure R n).mp ⟨⟨(Reduction.topology R).symm p⟩,fun q ↦ smooth (h q)⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
