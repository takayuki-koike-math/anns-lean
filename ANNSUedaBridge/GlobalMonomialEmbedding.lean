module

public import ANNSUedaBridge.GlobalMonomialMap

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The germ of a homogeneous polynomial determines its global coefficient -/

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

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
theorem zero_mem_center (i : P.I) (x : X) : Line.insert P u i x 0 ∈ center V := by
  change P.write i x (fun _ => phaseOf (u i) * 0) = 0
  simp only [mul_zero]
  exact map_zero (P.write i x)

theorem include_injective (n : ℕ) : Injective (includeTerm P u p h e n) := by
  intro v w f
  apply value_ext P u p
  intro i x hi
  let y : center V := ⟨_,zero_mem_center P u i x⟩
  have q := congrArg (fun a => (GlobalSections.atPoint y a).val) f
  change (GlobalSections.atPoint y (includeTerm P u p h e n v)).val =
    (GlobalSections.atPoint y (includeTerm P u p h e n w)).val at q
  rw [include_at,include_at] at q
  have r := Filter.Germ.coe_eq.mp q
  rw [nhdsSet_singleton] at r
  have t := (insert_continuous P u hi 0).eventually r
  have o : ∀ᶠ z : ℂ in 𝓝[≠] 0,z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,hz,hv⟩ := (o.and (t.filter_mono nhdsWithin_le_nhds)).exists
  rw [monomial_insert P u h p v hi z,monomial_insert P u h p w hi z] at hv
  exact mul_right_cancel₀ (pow_ne_zero n hz) hv

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
