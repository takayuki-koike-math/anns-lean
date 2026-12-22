module

public import ANNSUedaBridge.GlobalExtract

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Orthogonality of homogeneous powers on the zero section -/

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

include hd

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
theorem mono_weight (m : ℕ) (v : Global P u p n) (z : Total V) :
    d.weight m (monomial P u p v) z =
    expand (stageDisc 0) (fun w => value P u p v (index P z.proj) z.proj * w^n) m *
      coord P u (index P z.proj) z ^ m := by
  refine Monomial.radial_piece (radial 0) (zero_mem 0) m
    (fun _ _ => analyticAt_const.mul (analyticAt_id.pow n)) _ ?_
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [hd,← Monomial.coord_scale P u (index P z.proj) z t]
  rfl

theorem on_weight (n : ℕ) (v : Global P u p n) :
    homogeneous d n (includeTerm P u p h e n v) = includeTerm P u p h e n v := by
  apply GlobalSections.ext
  intro y
  apply Subtype.ext
  rw [homogeneous_at,include_at,d.coefficient_apply (p:=y)
    (f:=monomial P u p v) n (include_at P u h p e v y)]
  have E : d.weight n (monomial P u p v) = monomial P u p v := by
    funext z
    rw [mono_weight P u p d hd n v z,Monomial.expand_power (radial 0)]
    rfl
  rw [E]

theorem off_weight (n m : ℕ) (v : Global P u p n) (hne : m ≠ n) :
    homogeneous d m (includeTerm P u p h e n v) = 0 := by
  apply GlobalSections.ext
  intro y
  apply Subtype.ext
  rw [homogeneous_at,map_zero,d.coefficient_apply (p:=y)
    (f:=monomial P u p v) m (include_at P u h p e v y)]
  have E : d.weight m (monomial P u p v) = 0 := by
    funext z
    rw [mono_weight P u p d hd m v z,Powers.expand_other (radial 0) _ n m hne,zero_mul]
    rfl
  rw [E]
  rfl

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
