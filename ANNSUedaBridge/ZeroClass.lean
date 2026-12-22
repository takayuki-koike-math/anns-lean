module

public import ANNSUedaBridge.ZeroCycle

/-! # ANNS IV.1.44. The degree-zero coefficient on derived H¹ as a continuous linear map. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 490000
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

variable (hz : (0:ℂ) ∈ A)

theorem term_project (v : Cycles P A) :
    constantTerm P u h r p l (project P A v) =
      baseProjection P l (atZero P u h r p hz v) := by
  let g := local_cocycle P u h r p v.property
  have e : toCycle P u h r p g = v := Subtype.ext (write_local P u h r p v.val)
  have t := baseCoeff_formula P u h r p l (Overlap.untwisted_zero _) g
  rw [← project_apply P u h r p g,e] at t
  exact t

variable [Countable P.I]

include h r l in
theorem quotient_onto : Surjective (project P A) := by
  let _ := oneTopology P A
  let _ := cycleTopology P A
  exact (project_quotient P (bundle_leray P h r l)).surjective

def term (hz : (0:ℂ) ∈ A) : HOne P A →ₗ[ℂ] BaseOne B where
  toFun := constantTerm P u h r p l
  map_add' x y := by
    obtain ⟨s,rfl⟩ := (quotient_onto P h r l) x
    obtain ⟨t,rfl⟩ := (quotient_onto P h r l) y
    rw [← map_add,term_project P u h r p l hz,term_project P u h r p l hz,
      term_project P u h r p l hz,map_add,map_add]
  map_smul' c x := by
    obtain ⟨s,rfl⟩ := (quotient_onto P h r l) x
    have e : project P A (c • s) = c • project P A s :=
      Scalar.classMap_smul P.total (complex P) (patch_cover P A) c s
    rw [← e,term_project P u h r p l hz,term_project P u h r p l hz,map_smul,map_smul]
    rfl

include l in
theorem term_continuous (v : BaseBasis P l) :
    let _ := oneTopology P A
    Continuous (term P u h r p l hz) := by
  let _ := oneTopology P A
  let _ := cycleTopology P A
  let _ := baseTopology P
  apply (project_quotient P (bundle_leray P h r l)).continuous_iff.mpr
  exact ((base_quotient P l v).continuous.comp (atZero_continuous P u h r p hz)).congr
    (fun z => (term_project P u h r p l hz z).symm)

end LinearTube
end
end ANNS.ChapterIV.JetTopology
