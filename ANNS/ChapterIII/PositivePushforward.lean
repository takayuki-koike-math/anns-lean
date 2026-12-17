module

public import ANNS.ChapterIII.CurrentDolbeault
public import ANNS.ChapterIII.PositiveCurrent

/-! # ANNS III.1, p.373. Positive measures under coordinate changes on open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open MeasureTheory Positivity

open Transport

/-- Zero extension of a test composed with a chart. -/
def scalarTestBack (h : Biholomorphic F G U V) : Test V →L[ℂ] Test U :=
  testCLM h (contDiffOn_const (c := (1:ℂ)))

theorem scalarTestBack_apply (h : Biholomorphic F G U V) (φ : Test V) (hx : x ∈ U) :
    scalarTestBack h φ x = φ (F x) := by
  rw [scalarTestBack,testCLM_apply _ _ _ hx,one_mul]

theorem finite_chart_image (h : Biholomorphic F G U V) {μ : Measure (H n)}
    (hm : LocallyIntegrableOn (fun _ ↦ (1:ℂ)) V μ) :
    LocallyIntegrableOn (fun _ ↦ (1:ℂ)) U (Measure.map G (μ.restrict V)) := by
  have hg := h.backward.continuousOn.aemeasurable (μ := μ) V.isOpen.measurableSet
  apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
  intro K hk hc
  have he : G ⁻¹' K ∩ (V : Set _) = F '' K := by
    ext y
    constructor
    · rintro ⟨hy,hv⟩
      exact ⟨G y,hy,h.right hv⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨show G (F x) ∈ K by rwa [h.left (hk hx)],h.map (hk hx)⟩
  have hsub : F '' K ⊆ V := image_subset_iff.mpr fun _ hy ↦ h.map (hk hy)
  have hi := hm.integrableOn_compact_subset hsub
    (hc.image_of_continuousOn (h.forward.continuousOn.mono hk))
  rw [integrableOn_const_iff,Measure.map_apply_of_aemeasurable hg hc.measurableSet,
    Measure.restrict_apply' V.isOpen.measurableSet,he]
  exact (integrableOn_const_iff).mp hi

theorem IsPositiveMeasure.transport (h : Biholomorphic F G U V)
    {S : Test V → ℂ} (hs : IsPositiveMeasure V S) :
    IsPositiveMeasure U (fun φ ↦ S (scalarTestBack h.symm φ)) := by
  obtain ⟨μ,hm,hs⟩ := hs
  refine ⟨Measure.map G (μ.restrict V),finite_chart_image h hm,fun φ ↦ ?_⟩
  have hg := h.backward.continuousOn.aemeasurable (μ := μ) V.isOpen.measurableSet
  dsimp only
  rw [hs,integral_map hg φ.continuous.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set _))
      (fun _ hy ↦ (scalarTestBack h.symm φ).zero_on_compl hy)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
  exact scalarTestBack_apply _ _ hy

end ANNS.ChapterIII.Bidegree
