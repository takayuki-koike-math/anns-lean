module

public import ANNS.ChapterIII.SiuAuxiliaryBalls
public import ANNS.ChapterIII.PshSliceSupport

/-! # ANNS III.2.103. Upper semicontinuity of the moving maximum, including degenerate balls. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1920000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent ComplexGeometry ComplexGeometry.Slice
open scoped ENNReal
variable {n k : ℕ} {U : Set (H n)} {x y z : H n} {v : H (n+k)}
    {u : H n → WithBot ℝ} {d t : ℝ}

theorem domain_open [NeZero k] (ho : IsOpen U) : IsOpen (domain k U) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have hi (i : Fin k) : ∀ᶠ w in 𝓝 v, ∀ b ∈ closedBall (0:H n) 1, step i b w ∈ U := by
    have hc : Continuous (fun p : H (n+k) × H n => step i p.2 p.1) := by
      simp only [step_apply]
      exact ((first n k).continuous.comp continuous_fst).add
        (((continuous_apply i).comp ((last n k).continuous.comp continuous_fst)).smul
          continuous_snd)
    have ha : ({v} : Set (H (n+k))) ×ˢ closedBall (0:H n) 1 ⊆
        (fun p : H (n+k) × H n => step i p.2 p.1) ⁻¹' U := by
      rintro ⟨w,b⟩ ⟨hw,hb⟩
      change w = v at hw
      subst w
      exact hv (step_mem i hb v)
    obtain ⟨S,T,hS,-,hvs,hT,hinc⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_closedBall (0:H n) 1) (ho.preimage hc) ha
    filter_upwards [hS.mem_nhds (hvs (mem_singleton v))] with w hw
    exact fun b hb => hinc (show (w,b) ∈ S ×ˢ T from ⟨hw,hT hb⟩)
  filter_upwards [eventually_all.mpr hi] with w hw
  intro y hy
  obtain ⟨i,b,hb,rfl⟩ := step_exists hy
  exact hw i b hb

def peak (u : H n → WithBot ℝ) (k : ℕ) (v : H (n+k)) : WithBot ℝ :=
  sSup (u '' fiber n k v)

theorem peak_spec (hu : Psh U u) (hv : v ∈ domain k U) :
    (∃ z ∈ fiber n k v, u z = peak u k v) ∧
      ∀ y ∈ fiber n k v, u y ≤ peak u k v := by
  obtain ⟨z,hz,hm⟩ := (hu.upper.mono hv).exists_isMaxOn
    ⟨_,mem_closedBall_self (norm_nonneg _)⟩ (isCompact_closedBall _ _)
  have he : IsGreatest (u '' fiber n k v) (u z) := by
    refine ⟨mem_image_of_mem u hz,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  have hh : u z = peak u k v := he.csSup_eq.symm
  exact ⟨⟨z,hz,hh⟩,fun _ hy => (hm hy).trans_eq hh⟩

theorem peak_upper [NeZero k] (ho : IsOpen U) (hu : Psh U u) :
    UpperSemicontinuousOn (peak u k) (domain k U) := by
  intro v hv a ha
  let W := {z | z ∈ U ∧ u z < a}
  have hw : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have he := hu.upper z hz.1 a hz.2
    rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz.1)] at he
    exact inter_mem (ho.mem_nhds hz.1) he
  have hW : v ∈ domain k W := fun _ hz => ⟨hv hz,((peak_spec hu hv).2 _ hz).trans_lt ha⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((domain_open hw).mem_nhds hW)] with w hw' hW'
  obtain ⟨z,hz,he⟩ := (peak_spec hu hw').1
  exact he ▸ (hW' hz).2

end ANNS.ChapterIII.SiuLevels

