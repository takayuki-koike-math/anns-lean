module

public import ANNS.ChapterIII.NadelDampedCurvature

/-! # ANNS III.2.136. Smooth changes of a metric by arbitrary real weights -/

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

namespace LineWeights

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096



open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
variable {v : X → ℝ} (a : A.RealCOn ∞ v univ)


include a in
theorem chart_smooth (d : P.Display) :
    ContDiffOn ℝ ∞ (v ∘ d.e.symm) d.domain := by
  intro z hz
  have h := (realC_iff d.admitted (d.e.map_target hz.1)).mp (a _ trivial)
  change ContDiffAt ℝ ∞ (v ∘ d.e.symm) (d.e (d.e.symm z)) at h
  rw [d.e.right_inv hz.1] at h
  exact h.contDiffWithinAt

def singular (v : X → ℝ) (hi : ∀ d : P.Display,
    LocallyIntegrableOn (v ∘ d.e.symm) d.domain volume) : P.SingularMetric where
  reference := h
  correction := v
  integrable := hi

def underlying : P.SingularMetric :=
  singular h v (fun d => (chart_smooth a d).continuousOn.locallyIntegrableOn
    d.domain.isOpen.measurableSet)

def shift : P.Metric where
  form := (underlying h a).form
  symm := (underlying h a).symm
  pos := (underlying h a).pos
  smooth d i j := (Complex.ofRealCLM.contDiff.comp_contDiffOn (chart_smooth a d).neg.exp).mul
    (h.smooth d i j)

theorem shift_pair (x : X) (u w : V x) :
    (shift h a).form x u w = (Real.exp (-v x) : ℂ) * h.form x u w := rfl

theorem shift_psi : h.ψ (shift h a) = v :=
  (h.psi_unique _ v (shift_pair h a)).symm

theorem ratio_shift (x : X) : h.ratio (shift h a) x = Real.exp (-v x) := by
  rw [← h.exp_psi,shift_psi]

theorem shift_weight (d : P.Display) :
    EqOn ((shift h a).weight d) (h.weight d + v) d.base := by
  intro x hx
  have he := h.psi_apply (shift h a) d hx
  rw [shift_psi] at he
  rw [Pi.add_apply]
  linarith

end LineWeights

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
