module

public import ANNSUedaBridge.BasePowerFunctions

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Reading Laurent terms in actual degree-zero sheaf cohomology -/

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

omit [T2Space X] [SecondCountableTopology X] in
theorem value_add (v w : Global P u p n) (hi : x ∈ P.U i) :
    value P u p (v+w) i x = value P u p v i x + value P u p w i x := by
  unfold value
  rw [map_add,coeffs_add _ _ _ _ _ _ _ hi]

omit [T2Space X] [SecondCountableTopology X] in
theorem value_smul (c : ℂ) (v : Global P u p n) (hi : x ∈ P.U i) :
    value P u p (c • v) i x = c * value P u p v i x := by
  unfold value
  rw [map_smul,coeffs_smul _ _ _ _ _ _ _ hi]

omit [T2Space X] [SecondCountableTopology X] in
theorem value_zero (n : ℕ) (hi : x ∈ P.U i) :
    value P u p (0 : Global P u p n) i x = 0 := by
  simpa only [zero_smul,zero_mul] using value_smul P u p 0 (0 : Global P u p n) hi

def term (r : Radial A) (n : ℕ) (e : FiberExpansion.Section B (adjust a u) A s) :
    Global P u p n :=
  (sections B (cover P) (trans P u p n)).symm
    (TwistSections.make B (cover P) (trans P u p n)
      (e.terms_hol r n) (e.section_law r n))

omit [T2Space X] [SecondCountableTopology X] in
theorem term_apply (n : ℕ) (e : FiberExpansion.Section B (adjust a u) A s) (hi : x ∈ P.U i) :
    value P u p (term P u p r n e) i x = terms A s n i x := by
  unfold value term
  rw [LinearEquiv.apply_symm_apply,make_coeffs _ _ _ _ _ x hi]

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
