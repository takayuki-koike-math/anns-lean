module

public import ANNSUedaBridge.FormalBaseSection
public import ANNSUedaBridge.AsymptoticGerm

/-! # ANNS IV.3.4. The class (245) persists on every open neighborhood and dies formally -/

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

open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open Sharp JetSystem

def onNeighborhood (W : Opens (Total V)) :
    HOne P ⊤ →+ Scalar.cohomology P.total W 1 :=
  Bump.restriction (complex P) (Scalar.unitSheaf P.total)
    (show W ≤ domain P ⊤ by rw [entire]; exact le_top) 1

omit [Finite P.I] in
include h in
theorem persists (x : HOne P ⊤)
    (hx : germ P 0 (restrictOne P (le_top : stageDisc 0 ≤ ⊤) x) ≠ 0)
    (W : Opens (Total V)) (hW : center V ⊆ (W : Set (Total V))) :
    onNeighborhood P W x ≠ 0 := by
  intro e
  apply hx
  obtain ⟨n,hn⟩ := cofinal P h W hW
  rw [← move P (Nat.zero_le n),trans]
  have j : W ≤ domain P ⊤ := by rw [entire]; exact le_top
  have k := Bump.restriction_comp (M:=Scalar.unitSheaf P.total)
    (complex P) (q:=1) hn j x
  exact congrArg (germ P n)
    (k.trans ((congrArg (Bump.restriction (complex P) (Scalar.unitSheaf P.total) hn 1)
      e).trans (map_zero _))) |>.trans (map_zero _)

variable [ConnectedSpace X] (g : Good P.U)
include g in
theorem formula_245 (hn : ¬ IsOfFinAddOrder (line P)) (he : alpha P h = 0) :
    let _ := charted P b
    let _ := manifold P b
    ∃ t : Critical (adjust a 0) ⊤ 0,
      class245 P h p t ≠ 0 ∧ formalMap P b h l (class245 P h p t) = 0 ∧
      (∀ μ,truncate P b h l μ (class245 P h p t) = 0) ∧
      ∀ W : Opens (Total V),center V ⊆ (W : Set (Total V)) →
        onNeighborhood P W (criticalClass P 0 h Laurent.plane p t) ≠ 0 := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨t,z,q⟩ := exists245 P h g p hn he
  have w := (formalMap_kernel P b h l _).mpr q
  refine ⟨t,z,w,fun μ => ?_,persists P h _ z⟩
  exact (formalMap_jet P b h l μ _).symm.trans
    ((congrArg (JetSystem.coefficient (center V) μ) w).trans (map_zero _))

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
