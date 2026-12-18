module

public import ANNS.ChapterIII.ConeDominance

/-! # ANNS III.2.68. The sign involution fixes the quadratic morphism and negates both parameters -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

theorem neg_regular : Node.A.Regular Node.A (fun w ↦ -w) :=
  fun _ ↦ regular_plain.mpr (plain_iff.mpr analyticAt_id.neg)

def ι : P ⟶ P := Atlas.morphism neg_regular

theorem fixed : ι.val.base (0 : H 2) = (0 : H 2) := by
  change -(0 : H 2) = 0
  exact neg_zero

theorem covers : ι ≫ coverMap = coverMap := by
  apply (cancel_mono J.inclusionMap).mp
  rw [Category.assoc,composite]
  exact Atlas.unique regular (fun w ↦ (point_pi (-w)).symm.trans
    ((congrArg point (symmetry w)).trans (point_pi w)))

theorem neg_coord (i : Fin 2) :
    ι.val.c.app (op ⊤) (Node.coord i) = -Node.coord i := by
  apply ReducedFunctions.ext (example_2_31_i Node.A.manifold)
    (Components.manifold_reduced Node.A.manifold)
  intro p
  rw [map_neg]
  refine (LocRingSpC.remark_3_95 ι (V := ⊤) p (Node.coord i)).trans ?_
  exact (Atlas.value (A := Node.A) (Node.coord i) ⟨ι.val.base p.val,trivial⟩).trans
    (congrArg Neg.neg (Atlas.value (A := Node.A) (Node.coord i) ⟨p.val,trivial⟩).symm)

abbrev s := Node.parameter 0 0
abbrev t := Node.parameter 0 1

theorem param_regular (w : H 2) (i : Fin 2) : Node.parameter w i ∈ (LocalRing P w)⁰ :=
  PlaneCusp.axis_regular i ⟨w,trivial⟩

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
