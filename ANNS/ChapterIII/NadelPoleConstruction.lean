module

public import ANNS.ChapterIII.NadelWindow
public import ANNS.ChapterIII.NadelWeightData

/-! # ANNS III.2.134. All pole data on relatively compact charts, without global regularization -/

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

open Plurisubharmonic.Representation
open _root_.Metric
variable {Ω : Opens (H (n+1))} {z : H (n+1)} {r R : ℝ}
    (hu : Psh Ω w) (hc : _root_.IsPreconnected (Ω : Set (H (n+1)))) (hne : ∃ x ∈ Ω,w x ≠ ⊥)
    (he : ∀ y, φ y = extended (w (c.e y)))

abbrev coefficient (n m : ℕ) : ℝ := (Fintype.card (Fin (n+1)) + m : ℕ)

include hs hu hc hne he in
theorem jetWeight_ae (hΩ : c.e.target ⊆ Ω) (m : ℕ) :
    ∀ᵐ y ∂dV G,jetWeight c φ m y = (modelWeight w (coefficient n m) (c.e y) : EReal) := by
  have h' := (chart_ac G c.admitted hs).trans (Measure.restrict_mono hΩ (le_refl (MeasureTheory.volume : Measure (H (n+1)))) |>.absolutelyContinuous)
  have hd : Continuous c.e := continuous_iff_continuousAt.mpr fun y ↦ c.e.continuousAt (hs y)
  have ha := (proposition_2_82_L1 MeasureTheory.volume Ω.isOpen hc hu hne).2.1
  filter_upwards [ae_of_ae_map hd.aemeasurable (h'.ae_le ha),
    ae_of_ae_map hd.aemeasurable (h'.ae_le (logAddition_ae hu hc hne (coefficient n m)))]
    with y hy hk
  obtain ⟨a,ha'⟩ := WithBot.ne_bot_iff_exists.mp hy
  rw [jetWeight,he,modelWeight,Pi.add_apply,Plurisubharmonic.realValue,hk,WithBot.unbotD_coe,
    Plurisubharmonic.realValue,← ha',WithBot.unbotD_coe,EuclideanSpace.norm_sq_eq,
    EReal.coe_add,EReal.coe_add]
  rfl

include hu hc hne he in
theorem pole_data_psh (hr : r < R) (ht : c.e.target ⊆ ball z r)
    (hR : closedBall z R ⊆ Ω) (m : ℕ) :
    PoleData c g hs e G φ m := by
  have hp : 0 < coefficient n m := by unfold coefficient; positivity
  obtain ⟨hi,hb,⟨v,hv⟩⟩ := modelWeight_data hu hc hne hp
  exact pole_of_window c g hs e G hv hi hb hr ht hR (jetWeight_ae c hs G hu hc hne he
    (ht.trans ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr.le)).trans hR)) m)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
