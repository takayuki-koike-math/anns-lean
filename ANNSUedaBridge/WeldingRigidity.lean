module

public import ANNSUedaBridge.WeldingCentralizer

/-! # ANNS III.3.11. There is no other analytic conjugacy. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

theorem TraceAnalytic.continuousOn (p : TraceAnalytic h) : ContinuousOn h rim := by
  obtain ⟨K,a,e⟩ := p
  exact (show ContinuousOn K rim from fun _ hz =>
    (a _ hz).continuousAt.continuousWithinAt).congr e.symm

theorem TraceAnalytic.cancel_rotation (p : TraceAnalytic h) (t : x ∈ rim)
    (e : EqOn h (k ∘ rotBy x) rim) : TraceAnalytic k := by
  refine (p.comp (rotation_analytic _) (rotation_maps (rotBy_inv t))).congr ?_
  intro z hz
  rw [comp_apply,e (rotation_maps (rotBy_inv t) hz),comp_apply,rotBy,rotBy,
    mul_inv_cancel_left₀ (unit_ne t)]

/-- No analytic semiconjugacy from the irrational rotation exists, even without
assuming that the second semiconjugacy is injective or orientation preserving. -/
theorem Maximal.rigidity (a : Maximal f) (p : DifferentiableOn ℂ f inside)
    (q : Outer g) (t : MapsTo k rim rim) (s : Positive k)
    (e : EqOn f (g ∘ k) rim) (j : SurjOn k rim rim)
    (m : μ ∈ rim) (v : Aperiodic μ) (b : Conjugates μ k u)
    (y : MapsTo h rim rim) (z : Conjugates μ h u) : ¬ TraceAnalytic h := by
  intro r
  obtain ⟨c,hc,w⟩ := b.classify z m v s.continuousOn r.continuousOn j y
  exact a.nonanalytic p q t s e (r.cancel_rotation hc w)

end Welding
end
end ANNS.ChapterIII.Dynamics
