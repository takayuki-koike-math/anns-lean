module

public import ANNSUedaBridge.WeldingTransport

/-! # ANNS III.3.11. A criterion for a smooth conjugacy without analytic linearization. -/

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

open scoped ContDiff
variable {l m n : ℂ → ℂ}

/-- The map u and its inverse v are analytic. The smooth diffeomorphism
k (with inverse l) conjugates the rotation to u, and no analytic trace
even semiconjugates the rotation to u. -/
structure SmoothOnly (μ : ℂ) (u v k l : ℂ → ℂ) : Prop where
  unit : μ ∈ rim
  irrational : Aperiodic μ
  action : Diffeo u v
  analytic : TraceAnalytic u
  invAnalytic : TraceAnalytic v
  coordinate : Diffeo k l
  conjugacy : Conjugates μ k u
  obstruction : ∀ h, MapsTo h rim rim → Conjugates μ h u → ¬ TraceAnalytic h

theorem SmoothOnly.not_analytic (p : SmoothOnly μ u v k l) :
    ¬ TraceAnalytic k :=
  p.obstruction _ p.coordinate.maps p.conjugacy

theorem SmoothOnly.no_linearization (p : SmoothOnly μ u v k l)
    (d : Diffeo f g) (b : ∀ z ∈ rim, f (u z) = μ*f z) : ¬ TraceAnalytic f :=
  fun e => p.obstruction g d.back
    ((d.symm.conjugates_iff p.action.maps p.unit).mpr b) (d.analytic_inv e)

theorem SmoothOnly.no_inverse (p : SmoothOnly μ u v k l) :
    ¬ TraceAnalytic l :=
  fun e => p.not_analytic (p.coordinate.symm.analytic_inv e)

theorem Maximal.criterion (a : Maximal f) (p : DifferentiableOn ℂ f inside)
    (q : Outer g) (d : Diffeo k l) (e : EqOn f (g ∘ k) rim)
    (t : μ ∈ rim) (r : Aperiodic μ) (b : TraceAnalytic (transport k l μ)) :
    SmoothOnly μ (transport k l μ) (transport k l μ⁻¹) k l := by
  let w := d.transport t
  exact ⟨t,r,w,b,w.analytic_inv b,d,d.conjugates μ,fun _ m z =>
    a.rigidity p q d.maps d.pos e d.surj t r (d.conjugates μ) m z⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
