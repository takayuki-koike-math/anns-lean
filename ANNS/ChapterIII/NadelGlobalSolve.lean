module

public import ANNS.ChapterIII.NadelDampedMass
public import ANNS.ChapterIII.NadelDampedCurvature
public import ANNS.ChapterIII.NadelMetric

/-! # ANNS III.2.135. Solving the global equation for locally square-integrable data -/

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

omit [T2Space X] in
theorem twist_ideal (a : Damping A v) (s : P.SingularMetric) :
    (twist a s).multiplier g = s.multiplier g := by
  apply DefiningIdeal.ext_stalk
  intro y
  apply Ideal.ext
  intro z
  obtain ⟨U,hu,f,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  rw [SingularMetric.multiplier,SingularMetric.multiplier,Multiplier.at_germ,Multiplier.at_germ]
  apply Multiplier.shift_continuous (X := X) (μ := dV g) (x := y) (u := v) a.cont.continuousAt
  exact Eventually.of_forall fun x => EReal.coe_add _ _

omit [T2Space X] in
theorem twist_input (a : Damping A v) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) : RegularizationInput g (twist a s) ε := by
  intro hg hφ hc hp _
  obtain ⟨F,δ,hF⟩ := reg hg hφ hc hp hs
  exact ⟨_,δ,damp_regularizes g a hF⟩

variable (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    (hw : MeasurableCoefficients g h w) (hz : WeaklyClosed g h w)
    (hm : LocallyIntegrable (fieldMass g h s w) (dV g))

include hg hφ hc hp hs hw hz hm

/-- The global analytic step in III.2.135. Only the regularization of the
    original metric is required. No global mass bound is assumed. -/
theorem solve_local_mass (reg : RegularizationInput g s ε) :
    ∃ f, MeasurableCoefficients g h f ∧ WeakDerivative g h f w ∧
      LocallyIntegrable (fieldMass g h s f) (dV g) := by
  obtain ⟨v,a,hm',hi'⟩ := weighted_pair g h hφ hc hp hm
  obtain ⟨f,hf,hd,hf',_⟩ := theorem_2_113 g h hg hφ hc hp
    (twist_lower g a hs) hw hz hm' hi' (twist_input g a hs reg)
  exact ⟨f,hf,hd,recover_local g h a hf'⟩

theorem solve_smooth (he : s.Equivalent (SingularMetric.ofSmooth k)) :
    ∃ f, MeasurableCoefficients g h f ∧ WeakDerivative g h f w ∧
      LocallyIntegrable (fieldMass g h s f) (dV g) :=
  solve_local_mass g h hg hφ hc hp hs hw hz hm (regularization_if_smooth g k he)

end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
