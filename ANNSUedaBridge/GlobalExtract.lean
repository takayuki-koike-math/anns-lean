module

public import ANNSUedaBridge.GlobalOnDisc
public import ANNSUedaBridge.TwistedTransitions

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The weight operator reads the coefficient of a global section -/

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

omit [ChartedSpace (ℂ × ℂ) (Total V)] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
def sectionTerm (h : P.IsUnitaryFlat) (i n : ℕ) (f : Line.Sections P (stageDisc i)) :
    Global P u p n :=
  term P u p (radial i) n (p.family u h (radial i) f)

include hd

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
theorem weight_section (i n : ℕ) (f : Line.Sections P (stageDisc i)) (z : Total V) :
    d.weight n (Scalar.extend P.total (complex P) f) z =
      monomial P u p (sectionTerm P u p h i n f) z := by
  obtain ⟨j,hj⟩ := P.cover z.proj
  rw [monomial_at P u h p _ hj,sectionTerm,term_apply P u (radial i) p _ _ hj]
  refine Monomial.radial_piece (radial i) (zero_mem i) n
    (((p.family u h (radial i) f).hol j).fiber hj) (coord P u j z) ?_
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [hd,← Monomial.coord_scale P u j z t]
  change _ = localFamily P u f j (LinearModel.scale t z).proj _
  unfold localFamily
  rw [insert_coord P u (z:=LinearModel.scale t z) hj]

theorem extract (i n : ℕ) (f : Line.Sections P (stageDisc i)) :
    homogeneous d n (trace P e i f) =
      includeTerm P u p h e n (sectionTerm P u p h i n f) := by
  apply GlobalSections.ext
  intro y
  apply Subtype.ext
  rw [homogeneous_at,include_at,d.coefficient_apply (p:=y)
    (f:=Scalar.extend P.total (complex P) f) n rfl]
  rw [funext (weight_section P u h p d hd i n f)]

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
