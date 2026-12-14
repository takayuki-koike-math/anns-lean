module

public import ANNS.ChapterI.MeasurableBundleQuotient

/-! # Compatible local a.e. classes are exactly global measurable section classes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

def familyRepresentative (f : C.MeasurableFamily μ) : C.Index → E → Fin r → ℂ :=
  fun j y i ↦ f j i y

theorem rawLocalValue_sectionClasses_ae (s : C.measurableSections μ) (j : C.Index) :
    ∀ᵐ y ∂μ.restrict (C.chart j).target,
      C.rawLocalValue (C.familyRepresentative μ (C.sectionClasses μ s)) j ((C.chart j).symm y)=
        s.val ((C.chart j).symm y) := by
  filter_upwards [ae_all_iff.mpr (C.sectionClasses_coe μ s j),
    ae_restrict_mem (C.chart j).open_target.measurableSet] with y hy hyt
  simp only [rawLocalValue,(C.chart j).right_inv hyt]
  change (C.trivialization j).symmₗ ℂ ((C.chart j).symm y)
    (fun i ↦ C.sectionClasses μ s j i y)=s.val ((C.chart j).symm y)
  rw [show (fun i ↦ C.sectionClasses μ s j i y)=C.sectionCoordinate s.val j y from funext hy]
  exact (C.trivialization j).symmₗ_linearMapAt (C.source_subset j ((C.chart j).map_target hyt)) _

def compatibleMeasurableClasses : Submodule ℂ (C.MeasurableFamily μ) := (C.sectionClasses μ).range

variable [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]

/-- This range is precisely the ordinary overlap kernel in I.8.15; no gluing condition is assumed. -/
theorem mem_compatibleMeasurableClasses_iff (f : C.MeasurableFamily μ) :
    f ∈ C.compatibleMeasurableClasses μ ↔ C.AECompatible μ (C.familyRepresentative μ f) := by
  constructor
  · rintro ⟨s,rfl⟩ j k
    let e := C.mixedTransition C j k
    have hj := ae_restrict_of_ae_restrict_of_subset
      (show e.source ⊆ (C.chart j).target from inter_subset_left)
        (C.rawLocalValue_sectionClasses_ae μ s j)
    have hk := ae_restrict_of_ae_restrict_of_subset
      (show e.target ⊆ (C.chart k).target from inter_subset_left)
        (C.rawLocalValue_sectionClasses_ae μ s k)
    filter_upwards [hj,(C.mixedTransition_quasiMeasurePreserving C μ j k).ae hk,
      ae_restrict_mem e.open_source.measurableSet] with y hyj hyk hys
    have h := (congrArg (fun x : M ↦
      C.rawLocalValue (C.familyRepresentative μ (C.sectionClasses μ s)) k x=s.val x)
        (C.mixedTransition_inverse C j k hys)).mp hyk
    exact hyj.trans h.symm
  · intro hf
    let s : C.measurableSections μ := ⟨C.rawGlue (C.familyRepresentative μ f),
      fun j i ↦ C.rawGlue_coordinate_aestronglyMeasurable μ _ hf
        (fun k a ↦ (f k a).aestronglyMeasurable) j i⟩
    refine ⟨s,?_⟩
    funext j i
    apply AEEqFun.ext
    exact (C.sectionClasses_coe μ s j i).trans
      ((C.rawGlue_coordinate_ae μ _ hf j).mono (fun _ h ↦ congrFun h i))

/-- The gluing equivalence identifies global a.e. classes with compatible local a.e. classes. -/
def measurableGluingEquiv : C.MeasurableClasses μ ≃ₗ[ℂ] C.compatibleMeasurableClasses μ :=
  (C.sectionClasses μ).quotKerEquivRange

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] [BorelSpace E] in
theorem measurableGluingEquiv_mk (s : C.measurableSections μ) :
    (C.measurableGluingEquiv μ (C.measurableClassMk μ s)).val=C.sectionClasses μ s := rfl

def gluedMeasurableSection (f : C.compatibleMeasurableClasses μ) : C.measurableSections μ :=
  ⟨C.rawGlue (C.familyRepresentative μ f.val),
    fun j i ↦ C.rawGlue_coordinate_aestronglyMeasurable μ _
      ((C.mem_compatibleMeasurableClasses_iff μ f.val).mp f.property)
      (fun k a ↦ (f.val k a).aestronglyMeasurable) j i⟩

theorem sectionClasses_gluedMeasurableSection (f : C.compatibleMeasurableClasses μ) :
    C.sectionClasses μ (C.gluedMeasurableSection μ f)=f.val := by
  funext j i
  apply AEEqFun.ext
  exact (C.sectionClasses_coe μ _ j i).trans
    ((C.rawGlue_coordinate_ae μ _
      ((C.mem_compatibleMeasurableClasses_iff μ f.val).mp f.property) j).mono
        (fun _ h ↦ congrFun h i))

theorem measurableGluingEquiv_symm (f : C.compatibleMeasurableClasses μ) :
    (C.measurableGluingEquiv μ).symm f=C.measurableClassMk μ (C.gluedMeasurableSection μ f) := by
  apply (C.measurableGluingEquiv μ).injective
  apply Subtype.ext
  simpa only [LinearEquiv.apply_symm_apply,C.measurableGluingEquiv_mk] using
    (C.sectionClasses_gluedMeasurableSection μ f).symm

def compatibleMeasurableChangeCover (D : CoordinateCover (E := E) (r := r) B) :
    C.compatibleMeasurableClasses μ ≃ₗ[ℂ] D.compatibleMeasurableClasses μ :=
  (C.measurableGluingEquiv μ).symm.trans ((C.measurableChangeCover μ D).trans (D.measurableGluingEquiv μ))

theorem compatibleMeasurableChangeCover_mk (D : CoordinateCover (E := E) (r := r) B)
    (s : C.measurableSections μ) :
    (C.compatibleMeasurableChangeCover μ D (C.measurableGluingEquiv μ (C.measurableClassMk μ s))).val=
      D.sectionClasses μ (C.measurableRepresentativeChange μ D s) := by
  simp only [compatibleMeasurableChangeCover,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    C.measurableChangeCover_mk,D.measurableGluingEquiv_mk]

theorem compatibleMeasurableChangeCover_trans (D H : CoordinateCover (E := E) (r := r) B)
    (f : C.compatibleMeasurableClasses μ) :
    D.compatibleMeasurableChangeCover μ H (C.compatibleMeasurableChangeCover μ D f)=
      C.compatibleMeasurableChangeCover μ H f := by
  simp only [compatibleMeasurableChangeCover,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    C.measurableChangeCover_trans]

end ANNS.SmoothBundle.CoordinateCover
