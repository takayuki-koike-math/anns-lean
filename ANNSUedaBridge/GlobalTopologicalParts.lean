module

public import ANNSUedaBridge.GlobalProjective

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The projective limit and the product topology agree -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic GlobalSections
open scoped Manifold ContDiff
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] (e : SurfaceMatch P.total)

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

open scoped DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
variable (sp : d.Split)

variable [CompactSpace X]

def partsTVS (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (d : Dilation (center V))
    (hd : ∀ t y,d.act t y = LinearModel.scale t y) (sp : d.Split) (N : ℕ) :
    let _ := jetSpace (center V) N
    Partial P u p N ≃L[ℂ] Thick (center V) N := by
  let _ := jetSpace (center V) N
  let _ := part_finite P u p N
  let _ := partial_separated P u p N
  exact LinearModel.moduleEquiv (parts P u p h e d hd sp N)

def productIso (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (d : Dilation (center V))
    (hd : ∀ t y,d.act t y = LinearModel.scale t y) (sp : d.Split) :
    let _ := projective (center V)
    Completion (center V) ≃L[ℂ] (∀ n, ↥(Global P u p n)) := by
  let _ : ∀ n,TopologicalSpace (Thick (center V) n) := jetSpace (center V)
  let _ := projective (center V)
  let r := LinearEquiv.ofBijective _ (components_bijective P u h p e d hd sp)
  let b := partsTVS P u p h e d hd sp
  refine { r with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_pi
    intro n
    exact (continuous_apply (Fin.last n)).comp ((b n).symm.continuous.comp
      ((projective_iff (center V) id).mp continuous_id n))
  · apply (projective_iff (center V) r.symm).mpr
    intro N
    have h₁ : Continuous (fun x : ∀ n, ↥(Global P u p n) =>
        (fun k : Fin (N+1) => x k.val : Partial P u p N)) :=
      continuous_pi fun k => continuous_apply k.val
    refine ((b N).continuous.comp h₁).congr fun a => ?_
    apply (parts P u p h e d hd sp N).symm.injective
    change (parts P u p h e d hd sp N).symm
      (parts P u p h e d hd sp N (fun k => a k.val)) = _
    rw [LinearEquiv.symm_apply_apply]
    funext i
    rw [coordinate_eq]
    exact congrFun (r.apply_symm_apply a).symm i.val

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
