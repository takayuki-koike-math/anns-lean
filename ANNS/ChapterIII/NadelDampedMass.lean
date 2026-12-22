module

public import ANNS.ChapterIII.NadelTwist

/-! # ANNS III.2.135. Simultaneous global integrability and recovery on compact subsets -/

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

omit [SigmaCompactSpace X] in
theorem cost_local {f : X → ℝ} {μ : Measure X} (hc : Continuous ε) (hp : ∀ x,0 < ε x)
    (q : ℕ) (hf : LocallyIntegrable f μ) [LocallyCompactSpace X] :
    LocallyIntegrable (fun x => f x / degreeFactor (q+1) ε x) μ := by
  have hd : Continuous (degreeFactor (q+1) ε) := continuous_const.mul hc
  simp only [div_eq_mul_inv]
  exact hf.mul_continuous (hd.inv₀ fun x => (degreeFactor_pos q hp x).ne')

theorem weighted_pair (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x)
    (hm : LocallyIntegrable (fieldMass g h s w) (dV g)) :
    ∃ (v : X → ℝ) (a : Damping A v),
      Integrable (fieldMass g h (twist a s) w) (dV g) ∧
      Integrable (fun x => fieldMass g h (twist a s) w x / degreeFactor (q+1) ε x) (dV g) := by
  let := A.locallyCompact
  obtain ⟨c,hc'⟩ := hφ.shift
  let ρ := fun x => φ x+c
  have hk (y : ℝ) : IsCompact (closure {x | ρ x < y}) := by
    simpa only [ρ,lt_sub_iff_add_lt] using hφ.compact (y-c)
  obtain ⟨χ,a,h₁,h₂⟩ := both (ρ := ρ) (hφ.continuous.add continuous_const) hk hc' hm
    (cost_local hc hp q hm)
  refine ⟨_,damp hφ a c,?_,?_⟩
  · simp only [funext (twist_mass g h (damp hφ a c) s w)]
    exact h₁
  · simp only [twist_mass,mul_div_assoc]
    exact h₂

theorem recover_local (a : Damping A v) {f : ∀ x,Fibre g h p q x}
    (hf : Integrable (fieldMass g h (twist a s) f) (dV g)) :
    LocallyIntegrable (fieldMass g h s f) (dV g) := by
  let := A.locallyCompact
  have he : (fun x => Real.exp (v x) * fieldMass g h (twist a s) f x) =
      fieldMass g h s f := by
    funext x
    rw [twist_mass,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  exact he ▸ hf.locallyIntegrable.continuous_mul a.cont.rexp

end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
