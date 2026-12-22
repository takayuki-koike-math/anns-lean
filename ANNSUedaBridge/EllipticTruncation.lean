module

public import ANNSUedaBridge.GermWeightComparison
public import ANNSUedaBridge.TaylorCriterion

/-! # ANNS IV.3.4. The exact kernel of the analytic-to-jet map -/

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

variable (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

theorem truncate_iff (μ i : ℕ) (x : HOne P (stageDisc i)) :
    let _ := charted P b
    let _ := manifold P b
    truncate P b h l μ (germ P i x) = 0 ↔
      ∀ n : ℕ,n ≤ μ → Line.coeff P u h (radial i) p l x n = 0 := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  refine ((split P b).truncation_iff (cohomology P b h l (germ P i x)) μ).trans ?_
  exact forall_congr' fun n => forall_congr' fun _ =>
    Monomial.mode_iff P u h p l (compatible P b) (dilation P b)
      (fun t y => rfl) (reduced P b) i n x

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b)
include k in
theorem nonperiodic_jet (hn : ¬ IsOfFinAddOrder (line P)) (μ : ℕ) (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    truncate P b h l μ x = 0 ↔ zeroTerm P u h p l x = 0 := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨i,y,rfl⟩ := generate P x
  dsimp only
  refine (truncate_iff P b h l u p μ i y).trans ?_
  rw [zeroTerm_germ,constantTerm,baseCoeff_zero]
  refine ⟨fun f => f 0 (Nat.zero_le μ),fun t n _ => ?_⟩
  by_cases e : n = 0
  · subst n
    exact t
  exact positive_fiber P u h p l k hn i y (by omega)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
