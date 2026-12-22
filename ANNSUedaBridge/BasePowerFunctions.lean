module

public import ANNSUedaBridge.TwistedGlobalValues
public import ANNSUedaBridge.TwistedGlobalLaw
public import ANNSUedaBridge.TwistedPowers

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Degree-zero groups of all negative powers of the line on the base -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology

variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars



namespace FunctionsZero
open TwistSections
variable {n : ℕ}
local notation "S₀" => Line.baseSpace (B := B)

abbrev Global (n : ℕ) := Serre.Group B (powerSheaf P u p n) 0

abbrev trans (n : ℕ) : Closed ((-(n:ℤ)) • adjust a u) := closed_power (adjust_closed p.closed u) (-(n:ℤ))

def value (v : Global P u p n) :=
  coeffs B (cover P) (trans P u p n) (sections B (cover P) (trans P u p n) v)

theorem finite [CompactSpace X] (n : ℕ) : FiniteDimensional ℂ (Global P u p n) :=
  let _ : CompactSpace B.object.space := inferInstanceAs (CompactSpace X)
  (CoherentCech.locally_free_finite S₀ (Powers.rank P u p n).finite 0).1

omit [T2Space X] [SecondCountableTopology X] in
theorem value_hol (v : Global P u p n) : Hol B P.U (value P u p v) :=
  TwistSections.hol B _ _ _

omit [T2Space X] [SecondCountableTopology X] in
theorem value_law (v : Global P u p n) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    transition (adjust a u) i j x ^ n * value P u p v i x = value P u p v j x := by
  have e := TwistSections.relation B (cover P) (trans P u p n)
    (sections B (cover P) (trans P u p n) v) i j x hi hj
  rw [transition_power,zpow_neg,zpow_natCast] at e
  exact (congrArg (transition (adjust a u) i j x ^ n * ·) e.symm).trans
    (mul_inv_cancel_left₀ (pow_ne_zero n (transition_ne (adjust a u) i j x)) _)

omit [T2Space X] [SecondCountableTopology X] in
theorem value_ext {v w : Global P u p n}
    (e : ∀ i x,x ∈ P.U i → value P u p v i x = value P u p w i x) : v = w :=
  (sections B (cover P) (trans P u p n)).injective (TwistSections.coeffs_ext _ _ _ e)

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
