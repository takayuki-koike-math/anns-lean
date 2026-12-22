module

public import ANNS.ChapterIII.ExhaustionSquare
public import ANNS.ChapterIII.ClosedHessianForm
public import ANNS.ChapterIII.StrictChartSmooth
public import ANNS.ChapterIII.PerturbedHermitianMetric

/-! # ANNS III.2.113. A smooth plurisubharmonic exhaustion in the original atlas -/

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

open Plurisubharmonic Plurisubharmonic.Chain Plurisubharmonic.Strict
open Levi Hypersurface
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

/-- The sublevel condition on p.464, without connectedness or positivity. -/
structure PshExhaustion (A : Atlas X) (φ : X → ℝ) : Prop where
  smooth : A.RealCOn ∞ φ univ
  psh : A.PshOn (Plane.ofReal φ) univ
  compact : ∀ c : ℝ,IsCompact (closure {x | φ x < c})

namespace PshExhaustion

variable {φ : X → ℝ} (Hφ : PshExhaustion A φ)

include Hφ in
theorem continuous : Continuous φ := continuous_iff_continuousAt.mpr
  fun y ↦ (Hφ.smooth y trivial).continuousAt

include Hφ in
theorem shift : ∃ r : ℝ,∀ x,1 ≤ φ x + r := by
  obtain ⟨l,hl⟩ := ((Hφ.compact 0).image Hφ.continuous).bddBelow
  refine ⟨1 - min l 0,fun x ↦ ?_⟩
  have hb : min l 0 ≤ φ x := by
    rcases lt_or_ge (φ x) 0 with hx|hx
    · exact (min_le_left _ _).trans (hl ⟨x,subset_closure hx,rfl⟩)
    exact (min_le_right _ _).trans hx
  linarith

include Hφ in
theorem coord_smooth (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (φ ∘ c.symm) z := by
  have he := (realC_iff hc (c.map_target hz)).mp (Hφ.smooth _ trivial)
  change ContDiffAt ℝ ∞ (φ ∘ c.symm) (c (c.symm z)) at he
  rwa [c.right_inv hz] at he

include Hφ in
theorem semipositive (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    (matrix (φ ∘ c.symm) z).PosSemidef := by
  have hs : ContDiffOn ℝ 2 (φ ∘ c.symm) c.target := fun y hy ↦
    ((Hφ.coord_smooth hc hy).of_le (by simp)).contDiffWithinAt
  apply (proposition_2_81 c.open_target hs).mp _ _ hz
  have hp := psh_coords hc Hφ.psh
  rw [coordsOn,preimage_univ,inter_univ] at hp
  exact hp

end PshExhaustion

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
