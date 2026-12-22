module

public import ANNSUedaBridge.FormalIVBallSigns
public import ANNSUedaBridge.FormalIVSteinRadius
public import ANNSUedaBridge.FormalIVFrisch
public import ANNS.ChapterIII.OkaSpaceAtlas

/-! # ANNS IV.2.14. A single local presentation at every point of a closed block -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open ComplexTangent ReducedFunctions
open Oka.Stein Oka.Grauert
open Along ANNS.ChapterIV.SteinLimit.Poly
variable {r : ℝ}

def atBase (P : QuotientPatch R x) (y : P.ideal.base) : QuotientPatch R (P.i.val.base y) :=
  ⟨P.dim,P.domain,P.ideal,P.coherent,P.i,P.immersion,y,rfl⟩

def location (P : QuotientPatch R x) : OpenLift.image P.i → H P.dim :=
  coordinates P.ideal ∘ inverse P.i

theorem block_drawn (P : QuotientPatch R x) (z : H P.dim) (r : ℝ) (y : P.ideal.base) :
    drawn (atBase P y) (block (location P) z r) =
      drawn (atBase P y) univ ∩ Metric.closedBall z r := by
  have a (p : P.ideal.base) : P.i.val.base p ∈ block (location P) z r ↔
      coordinates P.ideal p ∈ Metric.closedBall z r := by
    constructor
    · rintro ⟨w,hw,e⟩
      have u : inverse P.i w = p := P.immersion.base_open.injective ((inverse_val P.i w).trans e)
      exact u ▸ (show coordinates P.ideal (inverse P.i w) ∈ Metric.closedBall z r from hw)
    · intro h
      exact ⟨(inverse P.i).symm p,show coordinates P.ideal
        (inverse P.i ((inverse P.i).symm p)) ∈ Metric.closedBall z r by
          rw [Homeomorph.apply_symm_apply]; exact h,rfl⟩
  ext w
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨⟨_,⟨p,trivial,rfl⟩,rfl⟩,(a p).mp hp⟩
  · rintro ⟨⟨_,⟨p,_,rfl⟩,rfl⟩,hp⟩
    exact ⟨_,⟨p,(a p).mpr hp,rfl⟩,rfl⟩

theorem block_semi (P : QuotientPatch R x) (z : H P.dim) (hr : 0 ≤ r) :
    Frisch.Semianalytic R (block (location P) z r) := by
  rintro _ ⟨w,_,rfl⟩
  rw [← inverse_val P.i w]
  refine ⟨atBase P (inverse P.i w),?_⟩
  rw [block_drawn]
  exact (drawn_analytic _ (Branches.analytic_germ (all_analytic R) _)).inter
    (closed_ball_signs z _ hr)

end Frisch

end ANNS.ChapterIV.SteinLimit
