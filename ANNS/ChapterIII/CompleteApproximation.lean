module

public import ANNS.ChapterIII.LengthTransfer
public import ANNS.ChapterIII.PerturbationOnCompact
public import ANNS.ChapterIII.CompactApproximationRange

/-! # ANNS III.2.111. Adding a positive multiple of a complete metric gives the required complete approximations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 435000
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

theorem perturb_complete (hc : b.Complete) {t : ℝ} (ht : 0 < t) :
    (a.perturb b t).Complete := by
  let k : ℝ≥0 := ⟨t⁻¹,(inv_pos.mpr ht).le⟩
  refine (a.perturb b t).length_transfer b hc (k := k) ?_
  intro x y
  have hh := a.perturb_distance b ht x y
  change b.lengthSep x y ≤ ENNReal.ofReal (k : ℝ) * _ at hh
  rw [ENNReal.ofReal_coe_nnreal] at hh
  exact hh

theorem approximable (ha : a.Kahler) (hb : b.Kahler) (hc : b.Complete) :
    HolBundle.Presentation.Hodge.Approximable a := by
  intro K hk C hC
  obtain ⟨t,ht,hr⟩ := a.perturb_compact b hk hC
  exact ⟨a.perturb b t,a.perturb_complete b hc ht,a.perturb_kahler b ha hb t,
    a.perturb_dominates b t,hr⟩

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
