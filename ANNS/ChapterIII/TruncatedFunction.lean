module

public import ANNS.ChapterIII.PshLocalization

/-! # ANNS III.2.82. Integrable truncations on measurable subsets of compact sets, in any dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical



variable {X : Type} {W K : Set X} {h : X → WithBot ℝ} {x : X} {b c : ℝ}

def cut (b : ℝ) (h : X → WithBot ℝ) (x : X) : ℝ := max b ((h x).unbotD b)

def realValue (h : X → WithBot ℝ) (x : X) : ℝ := (h x).unbotD 0

theorem cut_order (b : ℝ) (h : X → WithBot ℝ) (x : X) :
    b ≤ cut b h x ∧ h x ≤ (↑(cut b h x) : WithBot ℝ) :=
  ⟨floor_le b (fun _ ↦ h x) 0,le_clip b (fun _ ↦ h x) 0⟩

theorem cut_le : cut b h x ≤ c ↔ b ≤ c ∧ h x ≤ c :=
  clip_le_iff (u := fun _ ↦ h x) (z := 0)

theorem cut_lt : cut b h x < c ↔ b < c ∧ h x < c :=
  clip_lt_iff (u := fun _ ↦ h x) (z := 0)

theorem cut_coeff {a : ℝ} (he : h x = a) : cut b h x = max b a :=
  clip_coe (u := fun _ ↦ h x) (z := 0) he

variable [TopologicalSpace X]

theorem upper_cut (hh : UpperSemicontinuousOn h W) (b : ℝ) :
    UpperSemicontinuousOn (cut b h) W := by
  intro x hx c hc
  obtain ⟨hb,he⟩ := cut_lt.mp hc
  filter_upwards [hh x hx _ he] with y hy using cut_lt.mpr ⟨hb,hy⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem upper_measurable {v : X → ℝ} (hv : UpperSemicontinuousOn v W)
    (hw : MeasurableSet W) : AEStronglyMeasurable v (μ.restrict W) := by
  apply AEMeasurable.aestronglyMeasurable
  exact (aemeasurable_restrict_iff_comap_subtype hw).mpr
    (upperSemicontinuousOn_iff_restrict.mpr hv).measurable.aemeasurable

theorem cut_integrable (hk : IsCompact K) (hh : UpperSemicontinuousOn h K)
    (hs : W ⊆ K) (hw : MeasurableSet W) (hm : μ W < ⊤) (b : ℝ) :
    IntegrableOn (cut b h) W μ := by
  obtain ⟨M,hM⟩ := (upper_cut hh b).bddAbove_of_isCompact hk
  refine IntegrableOn.of_bound hm (upper_measurable ((upper_cut hh b).mono hs) hw) (|b|+|M|) ?_
  filter_upwards [ae_restrict_mem hw] with y hy
  exact abs_bound (cut_order b h y).1 (hM (mem_image_of_mem _ (hs hy)))

end ANNS.ChapterIII.Plurisubharmonic
