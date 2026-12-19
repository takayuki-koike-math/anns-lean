module

public import ANNS.ChapterIII.LocalizedTestEstimate
public import ANNS.ChapterIII.JointChernApproximation
public import ANNS.ChapterIII.DefectComparison

/-! # ANNS III.2.113. Simultaneous Friedrichs approximation at a fixed cutoff -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

open DisplayProbe DisplayProbe.ChernPart

variable {ρ m w : X → ℝ} {u : L2Forms g h p (q+1)}
    (E : Exhaustion g P) (i : ℕ)

/-- The factor two on the error disappears when removing the regularization.
Both derivative terms have coefficient one. -/
theorem localized_graph_bound (hg : g.Kahler) (hc : g.Complete)
    (hu : CostWithError g h u ρ m w)
    {M : ℝ} (hw : WindowBound (localized (E.terms i) w) M)
    {v : L2Forms g h p (q+1)} {z : L2Forms g h p q}
    (hv : v ∈ (dolbeault g h p (q+1)).ker) (hz : (v,z) ∈ (dolbeault g h p q).adjoint.graph) :
    ‖⟪u,v⟫_ℂ‖ ≤ allowance (∫ x,ρ x ∂dV g) (tailMass g E m i) (radius i)
      ‖v‖ 0 ‖z‖ (2 * defect g h (localized (E.terms i) w) v) := by
  obtain ⟨a,ha,hd,hb⟩ := simultaneous_dolbeault g h hc (graph_zero.mpr hv) hz
  let W := localized (E.terms i) w
  have he := ((tendsto_const_nhds (x := 2 * defect g h W v)).add
    ((tendsto_const_nhds (x := 2*M)).mul ((ha.sub (tendsto_const_nhds (x := v))).norm.pow 2)))
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero] at he
  have ht := allowance_limit (C := ∫ x,ρ x ∂dV g) (tendsto_const_nhds (x := tailMass g E m i))
    (tendsto_const_nhds (x := radius i)) ha.norm hd.norm hb.norm he
  rw [norm_zero] at ht
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) ha).norm ht
  exact Eventually.of_forall fun j ↦ (localized_test_bound g h E i hg hu (a j)).trans
    (allowance_mono (integral_nonneg hu.nonneg) (tail_nonnegative g E i hu.positive)
      (radius_pos i).le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl le_rfl
      (defect_compare g h hw _ v))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
