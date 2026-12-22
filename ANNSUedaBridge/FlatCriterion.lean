module

public import ANNSUedaBridge.SurfacePrinciple
public import ANNSUedaBridge.FlatPeriodic

/-! # ANNS IV.3.5–9. IV.3.6 and IV.3.8 on compact Riemann surfaces in unitary flat frames -/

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


open Best JetSystem
variable [ConnectedSpace X] (g : Good P.U)
variable {a : Edges P.U Torus} (p : Represents P a)

include p g

/-- (289) for the given transition functions. They need not be normalized
even when a tensor power is trivial. -/
theorem growth_criterion :
    Exponential (Best.Flat.C B a) ↔
      IsOfFinAddOrder (line P) ∨ (¬IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  by_cases t : IsOfFinAddOrder (line P)
  · refine iff_of_true (Best.Flat.periodic_exp B (cover P) p.closed g ?_) (Or.inl t)
    rw [← addOrderOf_pos_iff,p.order]
    exact addOrderOf_pos_iff.mpr t
  have o := nontorsion P 0 p t
  rw [adjust_class (cover P) p.closed] at o
  rw [Best.Flat.exponential_iff B (cover P) p.closed o g,alpha_eq P 0 h p,
    adjust_class (cover P) p.closed]
  exact ⟨fun e => Or.inr ⟨t,e⟩,fun f => (f.resolve_left t).2⟩

include h l in
/-- The three equivalent assertions for the actual sheaves and the best
constants, with no choice of a linear solver. -/
theorem theorem_3_6 :
    let _ := charted P b
    let _ := manifold P b
    (@T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      Injective (rhoHat (center V))) ∧
      (Injective (rhoHat (center V)) ↔ Exponential (Best.Flat.C B a)) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  refine ⟨(dilation P b).formal_injectivity (reduced P b) (center_compact P),?_⟩
  exact (analytic_injectivity P b h l).trans
    ((surface_injective P b h l g).trans (growth_criterion P h g p).symm)

include h l in
theorem formal_principle_iff_growth :
    let _ := charted P b
    let _ := manifold P b
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔ Exponential (Best.Flat.C B a) := by
  let _ := charted P b
  let _ := manifold P b
  exact (surface_formal_principle P b h l g).trans (growth_criterion P h g p).symm

omit [Finite P.I] g in
theorem constants_controlled (o : ¬ IsOfFinAddOrder (line P)) :
    ∃ K : ℝ,0 < K ∧ ∀ n : ℕ,1 ≤ n →
      Best.Flat.C B a n ≤ max 1 (K / Overlap.distanceSequence B (character P h) n) := by
  have t := nontorsion P 0 p o
  rw [adjust_class (cover P) p.closed] at t
  rw [character_eq P 0 h p,adjust_class (cover P) p.closed]
  obtain ⟨K,k,z⟩ := Best.Flat.bound_by_distance B (cover P) p.closed t
  exact ⟨K,k,fun n hn => (z n hn).2⟩

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
