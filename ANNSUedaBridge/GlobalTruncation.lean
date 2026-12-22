module

public import ANNSUedaBridge.GlobalPolynomial

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Finite neighborhoods as products of twisted sections -/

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

abbrev Partial (N : ℕ) := ∀ k : Fin (N+1), ↥(Global P u p k.val)

omit [ChartedSpace (ℂ × ℂ) (Total V)] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
theorem part_finite [CompactSpace X] (N : ℕ) : FiniteDimensional ℂ (Partial P u p N) := by
  let _ : ∀ k : Fin (N+1), FiniteDimensional ℂ (Global P u p k.val) :=
    fun k => finite P u p k.val
  unfold Partial
  infer_instance

omit [ChartedSpace (ℂ × ℂ) (Total V)] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
theorem partial_separated [CompactSpace X] (N : ℕ) : T2Space (Partial P u p N) := by
  let _ : ∀ k : Fin (N+1), FiniteDimensional ℂ (Global P u p k.val) :=
    fun k => finite P u p k.val
  unfold Partial
  infer_instance

def assemble (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (N : ℕ) :
    Partial P u p N →ₗ[ℂ] Along (center V) :=
  WeightSystem.block (includeTerm P u p h e) N

include hd in
theorem read_partial (N : ℕ) (x : Partial P u p N) (i : Fin (N+1)) :
    homogeneous d i.val (assemble P u p h e N x) = includeTerm P u p h e i.val (x i) :=
  WeightSystem.read_block _ _ (on_weight P u h p e d hd) (off_weight P u h p e d hd) N x i

variable [CompactSpace X]

def parts (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (d : Dilation (center V))
    (hd : ∀ t y,d.act t y = LinearModel.scale t y) (sp : d.Split) (N : ℕ) :
    Partial P u p N ≃ₗ[ℂ] Thick (center V) N :=
  LinearEquiv.ofBijective ((restrictJet (center V) N).comp (assemble P u p h e N))
    (WeightSystem.quotient (includeTerm P u p h e) (homogeneous d)
      (on_weight P u h p e d hd) (off_weight P u h p e d hd) (include_injective P u h p e)
      (restrictJet (center V) N) (detection sp N)
      (weight_lift P u h p e d hd) (restrict_surjective sp N))

theorem parts_apply (N : ℕ) (x : Partial P u p N) :
    parts P u p h e d hd sp N x = restrictJet (center V) N (assemble P u p h e N x) := rfl

theorem parts_eq (N : ℕ) (x : Partial P u p N) (y : Along (center V)) :
    parts P u p h e d hd sp N x = restrictJet (center V) N y ↔
      ∀ i : Fin (N+1),includeTerm P u p h e i.val (x i) = homogeneous d i.val y :=
  WeightSystem.same _ _ (on_weight P u h p e d hd) (off_weight P u h p e d hd)
    (restrictJet (center V) N) (detection sp N) x y

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
