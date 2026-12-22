module

public import ANNS.ChapterIII.NadelEquations

/-! # ANNS III.2.135. Exactness in positive degrees for global current representatives -/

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

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


/-- A global current with locally square-integrable coefficients in the
    given singular metric. Equality is checked in all bundle displays. -/
def HasLocalMass (s : P.SingularMetric) (T : P.CurrentForm ⊤ p q) : Prop :=
  ∃ f, MeasurableCoefficients g h f ∧ LocallyIntegrable (fieldMass g h s f) (dV g) ∧
    Describes g h T f

omit [T2Space X] in
theorem zero_mass (s : P.SingularMetric) (p q : ℕ) :
    HasLocalMass g h s (0 : P.CurrentForm ⊤ p q) :=
  ⟨0,measurable_zero g h _ _,mass_zero g h s _ _,describes_zero g h ⊤ _ _⟩

variable (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    {T : P.CurrentForm ⊤ n (q+1)}

include hg hφ hc hp hs

/-- The global equation in the weighted current complex. -/
theorem solve_current (reg : RegularizationInput g s ε)
    (ht : HasLocalMass g h s T) (hz : P.currentDbar ⊤ n (q+1) T = 0) :
    ∃ U, HasLocalMass g h s U ∧ P.currentDbar ⊤ n q U = T := by
  obtain ⟨a,δ,ha⟩ := reg hg ⟨φ,hφ⟩ hc hp hs
  obtain ⟨w,hw,hm,hT⟩ := ht
  have hw' := (closed_iff_current g h hφ ha.increases hw hm hT).mpr hz
  obtain ⟨f,hf,hd,hf'⟩ := solve_local_mass g h hg hφ hc hp hs hw hw' hm reg
  obtain ⟨U,hU,hwU⟩ := weak_describes g h hφ ha.increases hf hw hf' hm hd
  exact ⟨U,⟨f,hf,hf',hU⟩,describes_ext g h hwU hT⟩

theorem solve_smooth_current (he : s.Equivalent (SingularMetric.ofSmooth k))
    (ht : HasLocalMass g h s T) (hz : P.currentDbar ⊤ n (q+1) T = 0) :
    ∃ U, HasLocalMass g h s U ∧ P.currentDbar ⊤ n q U = T :=
  solve_current g h hg hφ hc hp hs (regularization_if_smooth g k he) ht hz


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
