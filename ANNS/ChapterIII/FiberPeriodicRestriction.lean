module

public import ANNS.ChapterIII.FiberPeriodicTensor

/-! # ANNS III.2.209 (246). Naturality of the power-coordinate product, on all tensors and for all radial inclusions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
variable (v : BaseBasis P l)
variable (hm : 0 < m) (t : Trivializes P u m) {n : ℤ}
variable [CompactSpace X] [ConnectedSpace X]
variable (ord : addOrderOf (line P) = m) {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
open scoped TensorProduct
variable [Countable P.I] (q : Radial D) (d : D ≤ A)

include d in
theorem powerImage_mono : powerImage D hm ≤ powerImage A hm :=
  Set.image_mono d

def tensorRestrict (B : ComplexGeometry.Atlas X) (hm : 0 < m) (d : D ≤ A) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := tensorTopology B (powerImage D hm)
    (BaseOne B ⊗[ℂ] Space (powerImage A hm)) →L[ℂ] (BaseOne B ⊗[ℂ] Space (powerImage D hm)) :=
  TensorOne.right _ (Kazama.restrict (powerImage_mono hm d))

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X] in
theorem tensorRestrict_pure (x₀ : BaseOne B) (ψ : Space (powerImage A hm)) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := tensorTopology B (powerImage D hm)
    tensorRestrict B hm d (x₀ ⊗ₜ[ℂ] ψ) =
      x₀ ⊗ₜ[ℂ] Kazama.restrict (powerImage_mono hm d) ψ :=
  TensorOne.right_pure _ _ _

omit [CompactSpace X] [ConnectedSpace X] [Countable P.I] in
theorem power_agrees (ψ : Space (powerImage A hm)) :
    Agrees P d (t.pull hm r ψ) (t.pull hm q (Kazama.restrict (powerImage_mono hm d) ψ)) := by
  intro z
  rw [Trivializes.pull_eval,Trivializes.pull_eval]
  exact Kazama.cut_eval (powerImage_mono hm d) ψ (t.map hm q z)

theorem equation_246_restrict (x : BaseOne B ⊗[ℂ] Space (powerImage A hm)) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := tensorTopology B (powerImage D hm)
    let _ := oneTopology P A
    let _ := oneTopology P D
    restrictOne P d (equation_246 P u r l hm t h ord k x) =
      equation_246 P u q l hm t h ord k (tensorRestrict B hm d x) := by
  let _ := tensorTopology B (powerImage A hm)
  let _ := tensorTopology B (powerImage D hm)
  let _ := oneTopology P A
  let _ := oneTopology P D
  obtain ⟨ψ,rfl⟩ := TensorOne.decompose (base_basis P l k).some.basis x
  rw [tensorRestrict_pure,equation_246_pure,equation_246_pure]
  exact cup_restrict P l _ d _ _ (power_agrees P u r hm t q d ψ)

theorem equation_246_symm_restrict (x : HOne P A) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := tensorTopology B (powerImage D hm)
    let _ := oneTopology P A
    let _ := oneTopology P D
    tensorRestrict B hm d ((equation_246 P u r l hm t h ord k).symm x) =
      (equation_246 P u q l hm t h ord k).symm (restrictOne P d x) := by
  let _ := tensorTopology B (powerImage A hm)
  let _ := tensorTopology B (powerImage D hm)
  let _ := oneTopology P A
  let _ := oneTopology P D
  apply (equation_246 P u q l hm t h ord k).injective
  rw [← equation_246_restrict P u h r l hm t ord k q d,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end ANNS.ChapterIII.FiberExpansion.Line


