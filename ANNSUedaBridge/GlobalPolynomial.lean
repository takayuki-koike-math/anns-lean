module

public import ANNSUedaBridge.GlobalFaithful

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The direct sum injects and has finite support in finite dimension -/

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

def polynomial (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) :
    (⨁ n, Global P u p n) →ₗ[ℂ] Along (center V) :=
  WeightSystem.realize (includeTerm P u p h e)

theorem polynomial_single (n : ℕ) (v : Global P u p n) :
    polynomial P u p h e (DirectSum.lof ℂ ℕ (fun k => ↥(Global P u p k)) n v) =
      includeTerm P u p h e n v :=
  WeightSystem.realize_single (includeTerm P u p h e) n v

include hd

theorem polynomial_weight (n : ℕ) (x : ⨁ k, Global P u p k) :
    homogeneous d n (polynomial P u p h e x) = includeTerm P u p h e n (x n) :=
  WeightSystem.read _ _ (on_weight P u h p e d hd) (off_weight P u h p e d hd) n x

theorem polynomial_injective : Injective (polynomial P u p h e) :=
  WeightSystem.independent _ _ (on_weight P u h p e d hd) (off_weight P u h p e d hd)
    (include_injective P u h p e)

include h e in
theorem finite_tail [FiniteDimensional ℂ (Along (center V))] :
    ∀ᶠ n in atTop, Subsingleton (Global P u p n) :=
  WeightSystem.tail_of_injective (includeTerm P u p h e) (polynomial_injective P u h p e d hd)

include e in
theorem weight_lift [CompactSpace X] (x : Along (center V)) (n : ℕ) :
    ∃ v : Global P u p n,homogeneous d n x = includeTerm P u p h e n v := by
  obtain ⟨i,f,rfl⟩ := represent P h e x
  exact ⟨_,extract P u h p e d hd i n f⟩

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
