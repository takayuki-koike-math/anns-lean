module

public import ANNS.ChapterIII.CurvesAndSurfaces
public import ANNS.ChapterIII.DimensionIllustrations
public import ANNS.ChapterIII.CubicExample

/-! # ANNS III.2.50. Reducedness, global irreducibility and smoothness are separate conditions -/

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

open Dimension Branches

theorem ThickLine.connected (k : ℕ) : ConnectedSpace (ThickLine.power k).object.space := by
  change ConnectedSpace (ThickLine.power k).support
  rw [ThickLine.support,← isConnected_iff_connectedSpace]
  have h : Convex ℝ (Node.axis 1) := by
    intro x hx y hy a b _ _ _
    change (a • x + b • y) 1 = 0
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,show x 1 = 0 from hx,show y 1 = 0 from hy,
      smul_zero,smul_zero,add_zero]
  exact ⟨⟨(0 : H 2),rfl⟩,h.isPreconnected⟩

theorem ThickLine.irreducible (k : ℕ) : GloballyIrreducible (ThickLine.power k).object := by
  let h := ThickLine.modelSpace k
  rw [irreducible_iff_connected h,Components.regularSet_eq]
  have e : Reduction.regular (Reduction.object (ThickLine.power k).object) = univ :=
    Set.eq_univ_of_forall (ThickLine.reduced_manifold k).chart
  rw [e,Set.image_univ,(Reduction.topology _).surjective.range_eq]
  let := ThickLine.connected k
  exact isConnected_univ

theorem double_curve :
    ComplexCurve (ThickLine.power 1).object ∧ GloballyIrreducible (ThickLine.power 1).object ∧
    ¬ Reduced (ThickLine.power 1).object := by
  refine ⟨⟨ThickLine.modelSpace 1,ThickLine.pure 1⟩,ThickLine.irreducible 1,fun h ↦ ?_⟩
  obtain ⟨p⟩ := (ThickLine.pure 1).1
  have := h p
  exact ThickLine.w_ne 0 p (eq_zero_of_pow_eq_zero (ThickLine.w_pow 1 p))

theorem crossing_curve : ComplexCurve Node.J.object ∧ Reduced Node.J.object ∧
    ¬ GloballyIrreducible Node.J.object :=
  ⟨⟨Node.space,node_pure⟩,Node.reduced,NodeBranches.not_global⟩

theorem cubic_curve : ComplexCurve NodalCubic.J.object ∧ Reduced NodalCubic.J.object ∧
    GloballyIrreducible NodalCubic.J.object ∧ ¬ IsRiemannSurface NodalCubic.J.object :=
  ⟨⟨NodalCubic.curve_space,NodalCubic.pure⟩,NodalCubic.reduced,NodalCubic.global_irreducible,
    fun h ↦ NodalCubic.singular (h.1.1.chart _)⟩

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
