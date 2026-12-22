module

public import ANNS.ChapterIII.RegularCompactDomination

/-! # ANNS III.2.96. Domination by the local mass of the regular part. -/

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
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}

namespace Weights

/-- The local mass density, extended by zero off the overlap. -/
def localMass (Q : ∀ i, View (e i) S g) (u : ι → X → ℝ)
    (D : Set X) (i : ι) : Model p → ℝ :=
  (Q i).sheet.domain.indicator ((Q i).sheet.density (D.indicator (u i)))

theorem localMass_integral (Q : ∀ i, View (e i) S g) (u : ι → X → ℝ)
    (D : Set X) (i : ι) :
    (∫ z, localMass Q u D i z) = (Q i).sheet.mass (D.indicator (u i)) :=
  integral_indicator (Q i).sheet.isOpen.measurableSet

theorem local_majorant (H : Weights e u) (Q : ∀ i, View (e i) S g)
    (ha : Control A p) (hi : InjOn g S)
    (hd : IsClosed D) (hs : D ⊆ S) (hm : MapsTo g D (A ∩ closedBall x r)) (hr : 0 ≤ r) :
    Majorant (localMass Q u D) ∧
      (∑' i, ∫ z, localMass Q u D i z) ≤ ha.rate * r^(p*2) := by
  obtain ⟨h₁,h₂⟩ := H.volume_bound Q ha hi hd hs hm hr
  simp_rw [localMass_integral]
  refine ⟨⟨?_,?_,by simp_rw [localMass_integral]; exact h₁⟩,h₂⟩
  · exact fun i => Set.indicator_nonneg (fun z _ => mul_nonneg
      (Set.indicator_nonneg (fun t _ => H.nonneg i t) _) (J_nonneg _))
  · exact fun i => (integrable_indicator_iff (Q i).sheet.isOpen.measurableSet).mpr
      ((Q i).bounded_weight (H.continuous i) (H.compact i)
        (H.inside i) (H.nonneg i) hd hs).finite

theorem local_norm (H : Weights e u) (Q : ∀ i, View (e i) S g)
    (hs : D ⊆ S)
    (hb : ∀ i z, z ∈ (e i).target → (e i).symm z ∈ D →
      ‖b i z‖ ≤ M * J ((Q i).sheet.frame z)) (i : ι) (z : Model p)
    (hz : z ∈ (e i).target) (hx : (e i).symm z ∈ D) :
    ‖weighted e u b i z‖ ≤ M * localMass Q u D i z := by
  have hq : z ∈ (Q i).sheet.domain := ⟨hz,hs hx⟩
  rw [localMass, indicator_of_mem hq, Sheet.density,
    indicator_of_mem (show (Q i).sheet.param z ∈ D from hx),
    weighted, norm_smul, Real.norm_of_nonneg (H.nonneg i _)]
  exact (mul_le_mul_of_nonneg_left (hb i z hz hx) (H.nonneg i _)).trans_eq
    (mul_left_comm _ _ _)

theorem dominated (H : Weights e u) (Q : ∀ i, View (e i) S g)
    (ha : Control A p) (hi : InjOn g S)
    (hd : IsClosed D) (hs : D ⊆ S) (hm : MapsTo g D (A ∩ closedBall x r))
    (hr : 0 ≤ r) (hc : 0 ≤ M)
    (hb : ∀ i z, z ∈ (e i).target → (e i).symm z ∈ D →
      ‖b i z‖ ≤ M * J ((Q i).sheet.frame z)) :
    Dominated e (weighted e u b) D :=
  ⟨_, (H.local_majorant Q ha hi hd hs hm hr).1.scale hc, H.local_norm Q hs hb⟩

end Weights

end ANNS.ChapterIII.RegularIntegration
