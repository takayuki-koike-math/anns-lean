module

public import ANNSUedaBridge.SurfaceCriterion

/-! # ANNS IV.3.5–9. Formal principle and Hausdorff property also for the torsion case -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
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
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer


variable [ConnectedSpace X] (g : Good P.U)
include g

/-- A periodic bundle needs no shrinking for the coefficient criterion.
The fixed-disc class itself vanishes. -/
theorem periodic_detection (o : IsOfFinAddOrder (line P)) (i : ℕ)
    (x : HOne P (stageDisc i)) :
    let _ := charted P b
    let _ := manifold P b
    formalMap P b h l (germ P i x) = 0 ↔ x = 0 := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨a,p⟩ := Line.represents h
  have m := addOrderOf_pos_iff.mpr o
  obtain ⟨u,t⟩ := trivialization h (Sharp.connected_patch g) m rfl
  have q : CoefficientTest P u a (stageDisc i) := periodic_test P u h (radial i) p m rfl t
  refine (formal_iff_coeff P b h l u p i x).trans ?_
  rw [coeff_zero_iff P u h (radial i) p l q x]
  refine ⟨fun f n => ?_,fun f n => f n⟩
  rcases n with n|n
  · exact f n
  exact coeff_neg P h l u p i x (Int.negSucc_lt_zero n)

theorem injective_of_periodic (o : IsOfFinAddOrder (line P)) :
    let _ := charted P b
    let _ := manifold P b
    Injective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  intro x y a
  apply sub_eq_zero.mp
  have z : formalMap P b h l (x - y) = 0 := by rw [map_sub,a,sub_self]
  obtain ⟨i,t,d⟩ := generate P (x - y)
  rw [← d] at z ⊢
  exact (congrArg (germ P i) ((periodic_detection P b h l g o i t).mp z)).trans (map_zero _)

theorem surface_injective :
    let _ := charted P b
    let _ := manifold P b
    Injective (formalMap P b h l) ↔
      IsOfFinAddOrder (line P) ∨ (¬IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  let _ := charted P b
  let _ := manifold P b
  by_cases o : IsOfFinAddOrder (line P)
  · exact iff_of_true (injective_of_periodic P b h l g o) (Or.inl o)
  refine (remark_3_8_injective P b h l g o).trans ?_
  exact ⟨fun e => Or.inr ⟨o,e⟩,fun f => (f.resolve_left o).2⟩

include l in
theorem surface_hausdorff :
    let _ := charted P b
    let _ := manifold P b
    @T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      IsOfFinAddOrder (line P) ∨ (¬IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  let _ := charted P b
  let _ := manifold P b
  exact (hausdorff_iff_injective P b h l).trans (surface_injective P b h l g)

include l in
/-- The formal principle for line bundles along the zero section of a
unitary flat line over an arbitrary compact connected Riemann surface. -/
theorem surface_formal_principle :
    let _ := charted P b
    let _ := manifold P b
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔
      IsOfFinAddOrder (line P) ∨ (¬IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  exact ((dilation P b).corollary_6_14 (reduced P b) (center_compact P)).trans
    (surface_hausdorff P b h l g)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
