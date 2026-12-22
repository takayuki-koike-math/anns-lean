module

public import ANNS.ChapterIII.MixedHodgeDecomposition
public import ANNS.ChapterIII.CommonHarmonicKernel

/-! # ANNS III.2.125. Transfer of the Dolbeault splitting across the Hodge star -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)

variable [T2Space X] [CompactSpace X]


omit [T2Space X] [CompactSpace X] in
theorem unstar_homogeneous {v : P.MixedForm U} (hv : P.ofDegree p q v.val) :
    unstarE g P U v = ((-1 : ℂ)^(p+q))⁻¹ • starE g P U v := by
  have e := congrArg (unstarE g P U) (star_square g hv)
  rw [inverse_left,map_smul] at e
  rw [e,inv_smul_smul₀ (by simp)]

theorem unstar_closed (hg : g.Kahler) {z : P.MixedForm ⊤}
    (hz : box g u.metric ⊤ z = 0) (ht : P.ofDegree p q z.val) :
    anti P ⊤ (unstarE g P ⊤ z) = 0 := by
  have e := (killed_by_all g u hg hz).2.2.2.1
  change starE g P ⊤ (anti P ⊤ (starE g P ⊤ z)) = 0 at e
  have f := congrArg (unstarE g P ⊤) e
  rw [inverse_left,map_zero] at f
  rw [unstar_homogeneous g ht,map_smul,f,smul_zero]

omit [T2Space X] [CompactSpace X] in
theorem unstar_exact {v : P.MixedForm U} (hv : P.ofDegree p q v.val) :
    unstarE g P U (anti P U v) ∈ LinearMap.range (holDag g P U) := by
  refine ⟨((-1 : ℂ)^(p+(q+1)))⁻¹ • unstarE g P U v,?_⟩
  rw [map_smul,unstar_homogeneous g (anti_type hv)]
  change _ • starE g P U (anti P U (starE g P U (unstarE g P U v))) = _
  rw [inverse_right]

omit [T2Space X] [CompactSpace X] in
theorem unstar_coexact (v : P.MixedForm U) :
    unstarE g P U (antiDag g h U v) = hol h U (starE g P U v) :=
  inverse_left g _

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
