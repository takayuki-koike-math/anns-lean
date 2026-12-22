module

public import ANNS.ChapterIII.NadelTestExpansion

/-! # ANNS III.2.135. The Hilbert pairing on one chart as evaluation against dual tests -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {d : P.Inside ⊤} (hc : IsCompact S) (hd : S ⊆ d.val.base)
    (c : Cut d) (he : ∀ y ∈ S,c.val y = 1) {v : Tests P p q} (hv : Supported v.val S)


def dualEvaluation (v : Tests P p q) (hv : Supported v.val S)
    (T : P.CurrentForm ⊤ p q) :=
  ∑ i : Slot d.val.dim 1 p q, action d.val.domain (T.val d i.1)
    (densityTest g h hc hd hv (c.test i) ⊗ₜ[ℂ] complementary (code i.2.1 i.2.2))

include hc hd he hv in
theorem smooth_pairing (u : Tests P p q) :
    ⟪embed g h p q v,embed g h p q u⟫_ℂ =
      dualEvaluation g h hc hd c v hv (asDistribution g h p q (embed g h p q u)) := by
  let f := fun x => atFibre g h p q x u
  let ψ := fun i : Slot d.val.dim 1 p q => densityTest g h hc hd hv (c.test i)
  have hr (i : Slot d.val.dim 1 p q) :
      action d.val.domain ((asDistribution g h p q (embed g h p q u)).val d i.1)
          (ψ i ⊗ₜ[ℂ] complementary (code i.2.1 i.2.2)) =
        ∫ z,fieldCoeff g h d f i z * ψ i z := by
    rw [read_action]
    change readCoeff i.2.1 i.2.2 (l2Column g h d (embed g h p q u) i.1) (ψ i) = _
    rw [l2Column,Bidegree.read_write,coordinateDistr_apply g h d _ (represents_test g h u)]
    exact Represents.coeffDistribution_apply g h d (represents_test g h u) i (ψ i)
  have hi (i : Slot d.val.dim 1 p q) (_ : i ∈ Finset.univ) :
      Integrable (fun z => fieldCoeff g h d f i z * ψ i z) MeasureTheory.volume :=
    regular_integrable _ ((represents_test g h u).coefficient_L1 g h d i) _
  rw [embed_inner,l2,dualEvaluation]
  simp only [show ∀ i, densityTest g h hc hd hv (c.test i) = ψ i from fun _ => rfl,hr]
  rw [← integral_finsetSum _ hi]
  refine exchange g d _ (point_continuous _ _ _ _)
    (fun y hy => point_off g h (.inr hv) (fun h => hy (hd h))) _ ?_
  exact ae_of_all _ (density_expansion g h hc hd c he hv u)

include hc hd he hv in
theorem pairing (u : L2Forms g h p q) :
    ⟪embed g h p q v,u⟫_ℂ = dualEvaluation g h hc hd c v hv (asDistribution g h p q u) := by
  have heq : Continuous fun u => dualEvaluation g h hc hd c v hv (asDistribution g h p q u) :=
    continuous_finsetSum _ fun i _ => distribution_continuous g h d p q i.1 _
  refine (embed_dense g h p q).induction_on u
    (isClosed_eq (continuous_const.inner continuous_id) heq) (fun t => ?_)
  exact smooth_pairing g h hc hd c he hv t


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
