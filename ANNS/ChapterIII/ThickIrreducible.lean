module

public import ANNS.ChapterIII.IrreducibleReduction
public import ANNS.ChapterIII.ReductionExamples

/-! # ANNS III.2.39. The double point is globally and locally irreducible, with a non-domain local ring -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

theorem at_smooth (h : IsComplexSpace R) (hx : NonSingularAt R x) : IrreducibleAt R x := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨a,_⟩ := hn.patch
  have := a.domain
  exact (reduced_iff h x).mpr this

open Atlas.DoublePoint Reduction

theorem thick_global (k : ℕ) : GloballyIrreducible (power k).object :=
  one_point (origin k) (unique k)

theorem thick_local (k : ℕ) (p : (power k).base) : IrreducibleAt (power k).object p :=
  (reduction_iff (complexSpace k) p).mpr
    (at_smooth (complex (complexSpace k)) (thick_smooth k _))

theorem double_point :
    GloballyIrreducible (power 1).object ∧ IrreducibleAt (power 1).object (origin 1) ∧
      ¬ Reduced (power 1).object ∧ ¬ IsDomain (stalk 1) :=
  ⟨thick_global 1,thick_local 1 _,not_reduced,fun _ ↦ not_reduced_stalk inferInstance⟩

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
