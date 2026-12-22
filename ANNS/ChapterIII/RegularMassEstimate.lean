module

public import ANNS.ChapterIII.RegularSheetMass

/-! # ANNS III.2.96. A uniform local bound for all finite sums and the full mass. -/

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
variable {ι : Type} {v : X → ℝ} {d : ℝ}

structure Control (A : Set (H n)) (p : ℕ) where
  k : ℕ
  projections : Finset (H n →L[ℂ] H p)
  coeff : ℝ
  pos : 0 < coeff
  few : ∀ L ∈ projections, ∀ y, Few (Points L A y) k
  dominates : ∀ M : H p →L[ℂ] H n, J M ≤ coeff * ∑ L ∈ projections, jac L M

theorem control_at (ha : AnalyticSetAt A x) (hx : x ∈ A)
    (hd : ringKrullDim (Oka.Third.LocalRing A x) = p) :
    ∃ U ∈ 𝓝 x, Nonempty (Control (A ∩ U) p) := by
  obtain ⟨U,hu,k,F,c,hc,hf,he⟩ := controlled_projections ha hx hd
  exact ⟨U,hu,⟨k,F,c,hc,hf,he⟩⟩

namespace Control
variable (Hc : Control A p)

def rate := Hc.coeff * ∑ L ∈ Hc.projections, cost Hc.k L

theorem rate_nonneg : 0 ≤ Hc.rate :=
  mul_nonneg Hc.pos.le (Finset.sum_nonneg fun _ _ => cost_nonneg _ _)

theorem finite_mass (P : ι → Sheet p S g) (v : ι → X → ℝ) (s : Finset ι)
    (hi : InjOn g S) (hr : 0 ≤ r) (ha : ∀ i ∈ s, (P i).Accepts (v i))
    (hf : ∀ i ∈ s, IntegrableOn ((P i).density (v i)) (P i).domain volume)
    (hw : ∀ i ∈ s, ∀ z ∈ S, v i z ≠ 0 → g z ∈ A ∩ closedBall x r)
    (hb : ∀ z ∈ S, ∑ i ∈ s, v i z ≤ 1) :
    ∑ i ∈ s, (P i).mass (v i) ≤ Hc.rate * r^(p*2) := by
  apply le_trans (Finset.sum_le_sum fun i h =>
    (P i).mass_le (ha i h) (hf i h) Hc.dominates)
  rw [← Finset.mul_sum,Finset.sum_comm,rate,mul_assoc,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun L h => Sheet.sum_charges P v s (Hc.few L h) hi hr ha hw hb) Hc.pos.le

theorem total_mass (P : ι → Sheet p S g) (v : ι → X → ℝ)
    (hi : InjOn g S) (hr : 0 ≤ r) (ha : ∀ i, (P i).Accepts (v i))
    (hf : ∀ i, IntegrableOn ((P i).density (v i)) (P i).domain volume)
    (hw : ∀ i, ∀ z ∈ S, v i z ≠ 0 → g z ∈ A ∩ closedBall x r)
    (hb : ∀ s : Finset ι, ∀ z ∈ S, ∑ i ∈ s, v i z ≤ 1) :
    Summable (fun i => (P i).mass (v i)) ∧
      (∑' i, (P i).mass (v i)) ≤ Hc.rate * r^(p*2) := by
  have hm (s : Finset ι) := Hc.finite_mass P v s hi hr (fun i _ => ha i)
    (fun i _ => hf i) (fun i _ => hw i) (hb s)
  have hs := summable_of_sum_le (fun i => (P i).mass_nonneg (ha i)) hm
  exact ⟨hs,hs.tsum_le_of_sum_le hm⟩

end Control

end ANNS.ChapterIII.RegularIntegration
