module

public import ANNS.ChapterIII.RegularRowMass
public import ANNS.ChapterIII.HorizontalVolume

/-! # ANNS III.2.96. A radius to the power twice the complex dimension for each projection. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}

def cost (k : ℕ) (L : H n →L[ℂ] H p) : ℝ :=
  k * ‖Source.base L‖ ^ (p*2) * volume.real (ball (0 : Model p) 1)

theorem cost_nonneg (k : ℕ) (L : H n →L[ℂ] H p) : 0 ≤ cost k L := by
  unfold cost
  positivity

theorem base_few (h : ∀ y, Few (Points L A y) k)
    (hi : InjOn g S) (hw : ∀ x ∈ S, w x ≠ 0 → g x ∈ A) (y : Model p) :
    Few {x | x ∈ S ∧ (Source.base L ∘ g) x = y ∧ w x ≠ 0} k := by
  apply (h (Atlas.Paired.join p y)).of_injective (g := g)
  · rintro x ⟨hx,hy,hn⟩
    refine ⟨hw x hx hn,?_⟩
    rw [← hy]
    exact ((Atlas.Paired.join p).apply_symm_apply (L (g x))).symm
  exact hi.mono (fun _ h => h.1)

theorem base_ball (L : H n →L[ℂ] H p) (hz : z ∈ closedBall x r) :
    Source.base L z ∈ closedBall (Source.base L x) (‖Source.base L‖ * r) := by
  rw [mem_closedBall,dist_eq_norm,← map_sub]
  exact ((Source.base L).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (norm_nonneg _))

theorem ball_mass (h : ∀ y, Few (Points L A y) k) (hi : InjOn g S)
    (hr : 0 ≤ r) (hw : ∀ z ∈ S, w z ≠ 0 → g z ∈ A ∩ closedBall x r)
    (hb : ∀ z ∈ S, ‖w z‖ ≤ 1)
    (hs : SumIntegral volume (row S (Source.base L ∘ g) w) c) :
    ‖c‖ ≤ cost k L * r^(p*2) := by
  have hm := mass_of_row (T := closedBall (Source.base L x) (‖Source.base L‖ * r))
    hs measure_closedBall_lt_top.ne measurableSet_closedBall
    (base_few h hi (fun z hz hn => (hw z hz hn).1)) hb
    (fun z hz hn => base_ball L (hw z hz hn).2)
  apply hm.trans_eq
  rw [Measure.addHaar_real_closedBall _ _ (mul_nonneg (norm_nonneg _) hr),
    show Module.finrank ℝ (Model p) = p * 2 by
      change Module.finrank ℝ (Fin (p*2) → ℝ) = p*2; simp,mul_pow,cost]
  ring

end ANNS.ChapterIII.RegularIntegration

