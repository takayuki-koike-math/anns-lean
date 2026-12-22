module

public import ANNSUedaBridge.NegativeModes

/-! # ANNS IV.3.5–9. The Taylor test on any compact Riemann surface -/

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

open JetSystem

theorem formal_iff_all (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    formalMap P b h l x = 0 ↔ ∀ μ, truncate P b h l μ x = 0 := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  refine ⟨fun e μ => ?_,fun f => ?_⟩
  · exact (formalMap_jet P b h l μ x).symm.trans
      ((congrArg (JetSystem.coefficient (center V) μ) e).trans (map_zero _))
  apply coefficient_injective (reduced P b) (center_compact P)
  funext μ
  exact (formalMap_jet P b h l μ x).trans ((f μ).trans (map_zero _).symm)

/-- The formal kernel is detected exactly by the individual coefficient classes. -/
theorem formal_iff_coeff (i : ℕ) (x : HOne P (stageDisc i)) :
    let _ := charted P b
    let _ := manifold P b
    formalMap P b h l (germ P i x) = 0 ↔
      ∀ n : ℕ,Line.coeff P u h (radial i) p l x n = 0 := by
  let _ := charted P b
  let _ := manifold P b
  refine (formal_iff_all P b h l _).trans ?_
  exact ⟨fun f n => (truncate_iff P b h l u p n i x).mp (f n) n le_rfl,
    fun e μ => (truncate_iff P b h l u p μ i x).mpr fun n _ => e n⟩

variable [ConnectedSpace X] (o : ¬ IsOfFinAddOrder (line P))

include o in
/-- Exactness on any smaller disc in the range of III.2.206, in terms of
the restriction to the completed sheaf. -/
theorem remark_3_8_disc (i : ℕ) (x : HOne P (stageDisc i)) (s : Radial D)
    (H : Overlap.Inside (stageDisc i) D (alpha P h)) :
    let _ := charted P b
    let _ := manifold P b
    restrictOne P H.1 x = 0 ↔ formalMap P b h l (germ P i x) = 0 := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨a,t⟩ := Line.represents h
  exact (exact_after_restriction P h l 0 t o i x s H).trans
    (formal_iff_coeff P b h l 0 t i x).symm

include o in
theorem injective_of_positive (e : 0 < alpha P h) :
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
  obtain ⟨j,w,H⟩ := inside e i
  exact (vanishes P i t).mpr ⟨j,w,(remark_3_8_disc P b h l o i t (radial j) H).mpr z⟩

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
