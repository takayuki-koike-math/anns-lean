module

public import ANNS.ChapterIII.NadelLocalLower
public import ANNS.ChapterIII.SingularSmallerBall

/-! # ANNS III.2.134. The local mollifier supplies all analytic hypotheses for the pole metric -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
open Matrix
variable {b : A.Pure (n+1)} (g : Fundamental.Metric b)
    (hs : ∀ y,y ∈ c.e.source) (e : P.Frame ⊤)
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (G : Fundamental.Metric b)
open Plurisubharmonic
variable {f : H (n+1) → ℝ} {w : H (n+1) → WithBot ℝ} {F : ℕ → H (n+1) → ℝ}
    {φ : X → EReal} {m : ℕ}

theorem pole_of_scalar (hu : Representation.RepOn c.e.target f w)
    (hF : Representation.Regularizes c.e.target f w
      (fun v ↦ (OneOne.h (1:OneOne.Mat (n+1)) v v).re) F)
    (he : ∀ᵐ y ∂dV G,jetWeight c φ m y = (f (c.e y) : EReal)) :
    PoleData c g hs e G φ m := by
  obtain ⟨hl,hr⟩ := from_chart_lower g c.admitted hs e hu hF
  refine ⟨from_chart c.admitted hs e hu,_,lowerScale_continuous g c.admitted hs,
    lowerScale_pos g c.e,hl,hr,?_⟩
  filter_upwards [he,from_chart_weight G c.admitted hs e hu] with y hy ht
  exact hy.trans (congrArg ((↑) : ℝ → EReal) ht.symm)

open _root_.Metric
variable {Ω : Opens (H (n+1))} {z : H (n+1)} {r R : ℝ}

theorem pole_of_window (hu : Representation.RepOn Ω f w)
    (hi : LocallyIntegrableOn f Ω volume)
    (hb : Representation.DominatesTrace Ω f (fun v ↦ (OneOne.h (1:OneOne.Mat (n+1)) v v).re))
    (hr : r < R) (ht : c.e.target ⊆ ball z r) (hR : closedBall z R ⊆ Ω)
    (he : ∀ᵐ y ∂dV G,jetWeight c φ m y = (f (c.e y) : EReal)) :
    PoleData c g hs e G φ m := by
  have hm := Representation.smaller_ball hi hu hb hr hR
  refine pole_of_scalar c g hs e G (F := fun j ↦ Mollifier.smooth (Mollifier.radius ((R-r)/2) j)
    ((closedBall z R).indicator f))
    (hu.mono (ht.trans ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr.le)).trans hR)))
    ?_ he
  exact ⟨hm.smooth,fun j ↦ (hm.psh j).mono ht,fun j y hy ↦ hm.bound j y (ht hy),
    fun y hy ↦ hm.decreases y (ht hy),hm.infimum.mono ht,fun y hy ↦ hm.increases y (ht hy),
    ae_restrict_of_ae_restrict_of_subset ht hm.metric_limit⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
