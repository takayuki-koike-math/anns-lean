module

public import ANNS.ChapterIII.PshSliceAlgebra

/-! # ANNS III.2.80. Formula (171), constants, finite maxima, sums and positive multiples. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {f g : E → WithBot ℝ} {x a v : E} {z : ℂ} {r : ℝ} {n : ℕ}

theorem formula_171 (hf : Psh U f) (hv : v ≠ 0) (hr : 0 < r)
    (hs : MapsTo (line a v) (closedBall 0 r) U) (b : ℝ) :
    f a ≤ (↑((2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π,
      clip b (f ∘ line a v) (circleMap 0 r θ)) : WithBot ℝ) := by
  have h := hf.disk a v hv r hr hs b
  rwa [circleAverage_def,smul_eq_mul] at h

theorem constant (U : Set E) (b : WithBot ℝ) : Psh U (fun _ ↦ b) := by
  have h {X : Type} [TopologicalSpace X] (W : Set X) :
      UpperSemicontinuousOn (fun _ ↦ b) W :=
    fun _ _ _ ha ↦ Eventually.of_forall fun _ ↦ ha
  refine ⟨h _,fun a v _ ↦ ⟨h _,fun z _ ↦ Eventually.of_forall fun r b' ↦ ?_⟩⟩
  have e : clip b' ((fun _ ↦ b) ∘ line a v) = fun _ ↦ clip b' ((fun _ ↦ b) ∘ line a v) z := rfl
  rw [e,circleAverage_const]
  exact le_clip _ _ _

theorem Psh.max (hf : Psh U f) (hg : Psh U g) (ho : IsOpen U) : Psh U (f ⊔ g) :=
  ⟨hf.upper.sup hg.upper,fun a v hv ↦ Slice.max_pair (ho.preimage (line_cont _ _))
    (hf.slice a v hv) (hg.slice a v hv)⟩

theorem Psh.add (hf : Psh U f) (hg : Psh U g) (ho : IsOpen U) : Psh U (f+g) :=
  ⟨upper_add hf.upper hg.upper,fun a v hv ↦ Slice.sum (ho.preimage (line_cont _ _))
    (hf.slice a v hv) (hg.slice a v hv)⟩

theorem Psh.scale_pos (hf : Psh U f) {c : ℝ} (hc : 0 < c) (ho : IsOpen U) :
    Psh U (scale c ∘ f) :=
  ⟨upper_scale hf.upper hc,fun a v hv ↦ Slice.positive (ho.preimage (line_cont _ _))
    (hf.slice a v hv) hc⟩

theorem finite_max {ι : Type} (s : Finset ι) {F : ι → E → WithBot ℝ}
    (ho : IsOpen U) (hF : ∀ i ∈ s, Psh U (F i)) : Psh U (s.sup F) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact bottom U
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (hF i (Finset.mem_insert_self _ _)).max
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) ho

theorem finite_sum {ι : Type} (s : Finset ι) {F : ι → E → WithBot ℝ}
    (ho : IsOpen U) (hF : ∀ i ∈ s, Psh U (F i)) : Psh U (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact constant U 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) ho

end ANNS.ChapterIII.Plurisubharmonic
