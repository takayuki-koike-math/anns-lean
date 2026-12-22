module

public import ANNS.ChapterIII.CompletenessTransfer
public import ANNS.ChapterIII.PerturbedLengthDistance

/-! # ANNS III.2.111. Transferring completeness for two Hermitian length distances without choosing components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

variable (b : Metric h)
open HodgeVolume Bidegree.FiberHodge
set_option backward.defeqAttrib.useBackward true

open scoped NNReal ENNReal

variable [T2Space X]
set_option maxHeartbeats 260000

theorem length_top :
    a.lengthSpace.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

theorem length_transfer (hc : b.Complete) {k : ℝ≥0}
    (hd : ∀ x y,b.lengthSep x y ≤ (k : ℝ≥0∞) * a.lengthSep x y) :
    a.Complete :=
  transfer a.lengthSpace b.lengthSpace (a.length_top.trans b.length_top.symm) k
    (fun x y ↦ hd x y) hc

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
