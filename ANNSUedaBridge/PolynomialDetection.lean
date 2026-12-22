module

public import ANNSUedaBridge.ReadingJets

/-! # ANNS IV.3.7. Vanishing above a fixed degree reduces separation to a finite jet -/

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

open Powers
variable {n m : ℕ}
open scoped DirectSum

theorem readJet_zero (N : ℕ) (y : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    readJet P b h l u p N y = 0 ↔ truncate P b h l N y = 0 := by
  let _ := charted P b
  let _ := manifold P b
  exact map_eq_zero_iff (parts P b h l u p N).symm (parts P b h l u p N).symm.injective

theorem full_test (N : ℕ) (tail : ∀ n, N < n → Subsingleton (Powers.Group P u p n))
    (y : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    formalMap P b h l y = 0 ↔ readJet P b h l u p N y = 0 := by
  let _ := charted P b
  let _ := manifold P b
  refine (formal_iff_all P b h l y).trans (Iff.trans ?_ (readJet_zero P b h l u p N y).symm)
  refine ⟨fun e => e N,fun e m => (truncation_kernel P b h l u p m y).mpr ?_⟩
  intro n _
  rcases le_or_gt n N with t|t
  · exact (truncation_kernel P b h l u p N y).mp e n t
  obtain ⟨v,r⟩ := weight_lift P b h l u p y n
  let _ := tail n t
  rw [r,Subsingleton.elim v 0,map_zero]

theorem readJet_bijective (N : ℕ)
    (tail : ∀ n, N < n → Subsingleton (Powers.Group P u p n)) :
    let _ := charted P b
    let _ := manifold P b
    Injective (formalMap P b h l) → Bijective (readJet P b h l u p N) := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  refine fun f => ⟨fun x y e => ?_,fun x => ⟨_,readJet_assemble P b h l u p N x⟩⟩
  apply sub_eq_zero.mp
  apply (map_eq_zero_iff _ f).mp
  apply (full_test P b h l u p N tail _).mpr
  rw [map_sub,e,sub_self]

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
