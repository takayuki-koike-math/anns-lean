module

public import ANNS.ChapterIII.PulledVolume

/-! # ANNS III.2.100. Pullback of compactly supported exterior tests by a proper holomorphic parametrization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

structure ProperParam (F : H p → H n) (W : Opens (H p)) (Ω : Opens (H n)) : Prop where
  sub : Substitution F W Ω
  proper : ∀ K : Set (H n),IsCompact K → K ⊆ Ω → IsCompact ((W : Set (H p)) ∩ F ⁻¹' K)

namespace ProperParam

open Transport Substitution
variable {g : H p → ℂ} {x : H p}

theorem raw_support (h : ProperParam F W Ω) (g : H p → ℂ) (φ : Test Ω) :
    tsupport (raw W F g φ) ⊆ (W : Set (H p)) ∩ F ⁻¹' tsupport φ := by
  apply closure_minimal _ (h.proper _ φ.hasCompactSupport φ.tsupport_subset).isClosed
  intro y hy
  by_cases hu : y ∈ W
  · refine ⟨hu,?_⟩
    by_contra hn
    apply hy
    rw [raw_apply _ _ hu,image_eq_zero_of_notMem_tsupport (show F y ∉ tsupport φ from hn),
      mul_zero]
  exact (hy (indicator_of_notMem hu _)).elim

theorem raw_smooth (h : ProperParam F W Ω) (hg : ContDiffOn ℝ ∞ g W) (φ : Test Ω) :
    ContDiff ℝ ∞ (raw W F g φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ W
  · have hf := (h.sub.smooth.contDiffAt (W.isOpen.mem_nhds hy))
    apply ((hg.contDiffAt (W.isOpen.mem_nhds hy)).mul
      (φ.contDiff.contDiffAt.comp y hf)).congr_of_eventuallyEq
    filter_upwards [W.isOpen.mem_nhds hy] with z hz using raw_apply g φ hz
  · have hz : y ∉ tsupport (raw W F g φ) := fun ht ↦ hy ((raw_support h g φ ht).1)
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)

theorem test_exists (h : ProperParam F W Ω) :
    ∃ P : Field (Test Ω) n →ₗ[ℂ] Field (Test W) p, ∀ w,
      includeForm W (P w) = h.sub.pullForm (includeForm Ω w) := by
  have hs (g : H p → ℂ) (hg : ContDiffOn ℝ ∞ g W) (a : Test Ω) :
      ∃ b : Test W, ∀ y : W, (testTable W).eval y b =
        g y * (testTable Ω).eval ⟨F y,h.sub.map y.property⟩ a :=
    ⟨⟨raw W F g a,raw_smooth h hg a,
        (h.proper _ a.hasCompactSupport a.tsupport_subset).of_isClosed_subset
          (isClosed_tsupport _) (raw_support h g a),
        (raw_support h g a).trans inter_subset_left⟩,
        fun y ↦ raw_apply g a y.property⟩
  obtain ⟨P,hP⟩ := h.sub.substitute _ _ hs
  refine ⟨P,fun w ↦ evaluate_ext fun y hy ↦ ?_⟩
  rw [pullForm_apply _ _ hy]
  exact (includeForm_apply _ ⟨y,hy⟩).trans ((hP w ⟨y,hy⟩).trans
    (congrArg (back (hol F y)) (includeForm_apply w ⟨F y,h.sub.map hy⟩).symm))

def pullTest (h : ProperParam F W Ω) : Field (Test Ω) n →ₗ[ℂ] Field (Test W) p :=
  (test_exists h).choose

theorem include_pullTest (h : ProperParam F W Ω) (w : Field (Test Ω) n) :
    includeForm W (pullTest h w) = h.sub.pullForm (includeForm Ω w) :=
  (test_exists h).choose_spec w

theorem pullTest_apply (h : ProperParam F W Ω) (w : Field (Test Ω) n) (hx : x ∈ W) :
    evaluate W x (includeForm W (pullTest h w)) = back (hol F x) (evaluate Ω (F x) (includeForm Ω w)) := by
  rw [include_pullTest,pullForm_apply _ _ hx]


theorem derivative (h : ProperParam F W Ω) (d : Side) (η : Field (Test Ω) n) :
    h.pullTest (onTests Ω d η) = onTests W d (h.pullTest η) := by
  apply includeForm_injective
  rw [h.include_pullTest,includeForm_derivative,formula_125,includeForm_derivative,h.include_pullTest]

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
