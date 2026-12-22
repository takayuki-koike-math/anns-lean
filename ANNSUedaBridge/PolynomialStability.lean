module

public import ANNSUedaBridge.PolynomialDetection

/-! # ANNS IV.3.7. Stabilization in finite dimension and the converse from separation -/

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

theorem separated_of_finite [FiniteDimensional ℂ (Germ P)] :
    let _ := charted P b
    let _ := manifold P b
    Injective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := finite_separated P h l
  dsimp only
  intro x y e
  have t := (formalMap_kernel P b h l (x-y)).mp (by rw [map_sub,e,sub_self])
  rw [closure_singleton] at t
  exact sub_eq_zero.mp (mem_singleton_iff.mp t)

include b h l in
theorem stabilization [FiniteDimensional ℂ (Germ P)] :
    ∀ᶠ N in atTop, Bijective (readJet P b h l u p N) := by
  obtain ⟨k,m⟩ := eventually_atTop.1 (finite_tail P b h l u p)
  filter_upwards [eventually_ge_atTop k] with N hN
  exact readJet_bijective P b h l u p N (fun n hn => m n (hN.trans hn.le))
    (separated_of_finite P b h l)

theorem finite_criterion :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (Germ P) ↔
      (∀ᶠ n in atTop, Subsingleton (Powers.Group P u p n)) ∧ Injective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  constructor
  · intro hf
    exact ⟨finite_tail P b h l u p,separated_of_finite P b h l⟩
  rintro ⟨f,e⟩
  obtain ⟨N,t⟩ := eventually_atTop.1 f
  let _ := part_finite P u p N
  exact FiniteDimensional.of_injective (readJet P b h l u p N)
    (readJet_bijective P b h l u p N (fun n hn => t n hn.le) e).1

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
