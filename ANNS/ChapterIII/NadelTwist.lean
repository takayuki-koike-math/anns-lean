module

public import ANNS.ChapterIII.NadelDamping
public import ANNS.ChapterIII.NadelSquareTrace

/-! # ANNS III.2.135. Twisting a singular metric without losing the curvature lower bound -/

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

variable {v : X → ℝ} (a : Damping A v)

include a in
theorem Damping.local_smooth (d : P.Display) :
    ContDiffOn ℝ ∞ (v ∘ d.e.symm) d.domain :=
  (a.smooth d.chart d.admitted).mono fun _ hz => hz.1

include a in
theorem Damping.local_integrable (d : P.Display) :
    LocallyIntegrableOn (v ∘ d.e.symm) d.domain volume :=
  (a.local_smooth d).continuousOn.locallyIntegrableOn d.domain.isOpen.measurableSet

include a in
theorem Damping.positive (d : P.Display) :
    nonnegativeTrace d.domain (v ∘ d.e.symm) := by
  apply (Representation.weak_iff (a.local_integrable d)).mpr
  exact ⟨_,(psh_coords d.admitted a.psh).mono (fun _ hz => ⟨hz.1,trivial⟩),EventuallyEq.rfl⟩

def twist (a : Damping A v) (s : P.SingularMetric) : P.SingularMetric where
  reference := s.reference
  correction := s.correction + v
  integrable d := (s.integrable d).add (a.local_integrable d)

theorem twist_weight (s : P.SingularMetric) (d : P.Display) :
    (twist a s).weight d = s.weight d + v := by
  funext x
  simp only [SingularMetric.weight,twist,Pi.add_apply]
  exact add_right_comm _ _ _

theorem twist_lower (hs : SingularLower g s ε) :
    SingularLower g (twist a s) ε := by
  intro d w ψ hn
  rw [twist_weight]
  change _ ≤ ∫ x,((s.weight d ∘ d.e.symm) x + (v ∘ d.e.symm) x) * traceDir w ψ x
  simp only [add_mul]
  rw [integral_add (trace_integrable (s.local_L1 d) w ψ)
    (trace_integrable (a.local_integrable d) w ψ)]
  exact (hs d w ψ hn).trans (le_add_of_nonneg_right (a.positive d w ψ hn))

theorem twist_mass (s : P.SingularMetric) (f : ∀ x, Fibre g h p q x) (x : X) :
    fieldMass g h (twist a s) f x = Real.exp (-v x) * fieldMass g h s f x := by
  simp only [fieldMass,bundleWeight,SingularMetric.rebase,twist,Pi.sub_apply,Pi.add_apply]
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
