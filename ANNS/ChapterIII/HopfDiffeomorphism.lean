module

public import ANNS.ChapterIII.HopfAngle
public import ANNS.ChapterIII.HopfSmoothProjection
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # ANNS III.2.129. The inverse in smooth local logarithms and the Hopf diffeomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open ComplexGeometry Filter
open scoped ContDiff Manifold
attribute [local instance] dimension
local notation "𝕊" => (ModelWithCorners.prod (𝓡 3) (𝓡 1))

def lift (u : Circle) (q : S × Circle) : domain := chart ha hb (q.1,turn u q.2)

theorem lift_smooth (q : S × Circle) : ContMDiffAt 𝕊 𝓘(ℝ,E) ∞ (lift ha hb q.2) q := by
  apply (ContMDiffAt.subtypeVal_comp_iff domain (lift ha hb q.2) q).mp
  let r : ℝ → ℝ := fun t ↦ Real.exp (t * Real.log a)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hs : ContMDiffAt 𝕊 𝓘(ℝ,ℝ) ∞ (fun z : S × Circle ↦ r (turn q.2 z.2)) q :=
    (hr.contMDiff _).comp q ((turn_smooth _).comp q contMDiffAt_snd)
  have hu : ContMDiff 𝕊 𝓘(ℝ,E) ∞ (fun z : S × Circle ↦ z.1.val) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  exact hs.smul (hu q)

theorem inverse_smooth :
    letI := (pure ha hb).charted
    ContMDiff 𝕊 𝓘(ℝ,H 2) ∞ (homeo ha hb).symm := by
  let := (pure ha hb).charted
  intro q
  have h := ((cover_smooth ha hb) _).comp q (lift_smooth ha hb q)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards with z
  apply (homeo ha hb).injective
  rw [Homeomorph.apply_symm_apply]
  change z = orbitMap ha hb (chart ha hb (z.1,turn q.2 z.2))
  rw [orbitMap_chart,turn_cover]

def diffeo :
    letI := (pure ha hb).charted
    Diffeomorph 𝓘(ℝ,H 2) 𝕊 (Space ha hb) (S × Circle) ∞ :=
  letI := (pure ha hb).charted
  { (homeo ha hb).toEquiv with
    contMDiff_toFun := forward_smooth ha hb
    contMDiff_invFun := inverse_smooth ha hb }

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
