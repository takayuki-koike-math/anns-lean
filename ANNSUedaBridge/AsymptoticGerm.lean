module

public import ANNSUedaBridge.EllipticPrinciple

/-! # ANNS IV.6.14. The germ of the explicit nonseparated class of (245) lies in the formal kernel. -/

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

open Sharp
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
variable [ConnectedSpace X] (g : Good P.U)
variable {a : Edges P.U Torus} (p : Represents P a)

def class245 (t : Critical (adjust a 0) ⊤ 0) : Germ P :=
  germ P 0 (restrictOne P (le_top : stageDisc 0 ≤ ⊤)
    (criticalClass P 0 h Laurent.plane p t))

include g in
theorem exists245 (hn : ¬ IsOfFinAddOrder (line P)) (he : alpha P h = 0) :
    ∃ t : Critical (adjust a 0) ⊤ 0,class245 P h p t ≠ 0 ∧
      class245 P h p t ∈ closure ({0} : Set (Germ P)) := by
  obtain ⟨q,_,_,_,f⟩ := asymptotic P 0 h p hn g he
  let x := criticalClass P 0 h Laurent.plane p q
  refine ⟨q,persistent P (i:=0) (restrictOne P (le_top : stageDisc 0 ≤ ⊤) x)
    ?_ (f _ (radial 0)).2.1⟩
  intro j w
  rw [trans]
  exact (f _ (radial j)).1

omit [ConnectedSpace X] in
theorem transport (x : Germ P) (hne : x ≠ 0) (hx : x ∈ closure ({0} : Set (Germ P))) :
    let _ := charted P b
    let _ := manifold P b
    let y := cohomology P b h l x
    y ≠ 0 ∧ y ∈ Kfor (center V) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := Families.natural (center V)
  let f := cohomology P b h l
  have q := (dilation P b).proposition_3_3 (reduced P b) (center_compact P)
  refine ⟨fun t => hne (f.injective (t.trans (map_zero f).symm)),?_⟩
  change f x ∈ (Kfor (center V) : Set _)
  rw [q]
  exact MapsTo.closure (f:=f) (s:=({0} : Set (Germ P))) (t:={0})
    (fun _ H => (congrArg f (mem_singleton_iff.mp H)).trans (map_zero f)) f.continuous hx

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
