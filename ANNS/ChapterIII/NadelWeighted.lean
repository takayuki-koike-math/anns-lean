module

public import ANNS.ChapterIII.NadelPastedMass

/-! # ANNS III.2.135. The weighted condition is local -/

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

/-- Weighted L² on an open set, defined using a representative on a
    neighbourhood of each point. The representative may be changed between
    neighbourhoods and no integrability at the boundary of U is imposed. -/
def Weighted (s : P.SingularMetric) (T : P.CurrentForm U p q) : Prop :=
  ∀ x ∈ U, ∃ (W : Opens X) (i : W ≤ U) (f : ∀ x,Fibre g h p q x), x ∈ W ∧
    MeasurableCoefficients g h f ∧ LocallyIntegrable (fieldMass g h s f) (dV g) ∧
    Describes g h (P.restrictCurrent p q i T) f

variable {τ : P.CurrentForm U p q}

omit [T2Space X] in
theorem restrict_weighted (ht : Weighted g h s τ) (i : T ≤ U) :
    Weighted g h s (P.restrictCurrent p q i τ) := by
  intro x hx
  obtain ⟨W,j,f,hw,hf,hm,hd⟩ := ht x (i hx)
  exact ⟨W ⊓ T,inf_le_right,f,⟨hw,hx⟩,hf,hm,describes_restrict g h hd inf_le_left⟩

omit [T2Space X] in
theorem represented_weighted (hf : MeasurableCoefficients g h f)
    (hm : LocallyIntegrable (fieldMass g h s f) (dV g)) (ht : Describes g h τ f) :
    Weighted g h s τ := fun _ hx => ⟨U,le_rfl,f,hx,hf,hm,ht⟩

omit [T2Space X] in
theorem weighted_zero (s : P.SingularMetric) (U : Opens X) (p q : ℕ) :
    Weighted g h s (0 : P.CurrentForm U p q) :=
  represented_weighted g h (measurable_zero g h p q) (mass_zero g h s _ _) (describes_zero g h U _ _)

omit [T2Space X] in
theorem weighted_of_local (H : ∀ x ∈ U, ∃ (W : Opens X) (i : W ≤ U),
    x ∈ W ∧ Weighted g h s (P.restrictCurrent p q i τ)) : Weighted g h s τ := by
  intro x hx
  obtain ⟨W,i,hw,h⟩ := H x hx
  obtain ⟨V,j,f,hv,hf,hm,hT⟩ := h x hw
  exact ⟨V,j.trans i,f,hv,hf,hm,hT⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
