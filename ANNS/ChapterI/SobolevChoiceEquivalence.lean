module

public import ANNS.ChapterI.SobolevNormComparison

/-! # I.8.23: canonical equivalence for every Sobolev norm choice

The actual identity on smooth sections extends to a continuous linear
equivalence between the Hilbert completions. The maps compose correctly
and commute with lowering the Sobolev order. No norm-comparison premise
is accepted: it was proved from the chart and partition data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C D : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (Q : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (D.chart j).source))

def sobolevChangePre (k : ℕ) : C.SobolevPreHilbert P k →L[ℂ] D.SobolevPreHilbert Q k :=
  ((D.sobolevSection Q k).comp ((C.changeCover D).toLinearMap.comp
    (C.sobolevSectionEquiv P k).symm.toLinearMap)).mkContinuous
      (C.sobolev_norm_change_bound D P Q k).choose (by
        intro f
        obtain ⟨s,rfl⟩ := (C.sobolevSectionEquiv P k).surjective f
        simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
        change ‖D.sobolevJetLM Q k (C.changeCover D s)‖ ≤
          (C.sobolev_norm_change_bound D P Q k).choose * ‖C.sobolevJetLM P k s‖
        simpa only [sobolev_norm_eq] using (C.sobolev_norm_change_bound D P Q k).choose_spec.2 s)

def sobolevChange (k : ℕ) : C.SobolevSpace P k →L[ℂ] D.SobolevSpace Q k :=
  (C.sobolevChangePre D P Q k).completion

theorem sobolevChange_inclusion (k : ℕ) (f : C.compatible) :
    C.sobolevChange D P Q k (C.sobolevInclusion P k f)=
      D.sobolevInclusion Q k (C.changeCover D f) := by
  change (C.sobolevChangePre D P Q k).completion ↑(C.sobolevSection P k f)=
    ↑(D.sobolevSection Q k (C.changeCover D f))
  rw [ContinuousLinearMap.completion_apply_coe]
  congr 1
  change D.sobolevSection Q k (C.changeCover D
    ((C.sobolevSectionEquiv P k).symm (C.sobolevSectionEquiv P k f)))=_
  rw [LinearEquiv.symm_apply_apply]

theorem sobolevChange_self (k : ℕ) :
    C.sobolevChange C P P k=ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  rw [C.sobolevChange_inclusion C P P k]
  have hs : C.changeCover C s=s := C.glue_injective (C.changeCover_preserves_section C s)
  rw [hs]
  rfl

theorem sobolevChange_comp (H : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (H.chart j).source)) (k : ℕ) :
    (D.sobolevChange H Q R k).comp (C.sobolevChange D P Q k)=C.sobolevChange H P R k := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  simp only [ContinuousLinearMap.comp_apply,sobolevChange_inclusion,changeCover_trans]

theorem sobolevChange_left_inverse (k : ℕ) :
    LeftInverse (D.sobolevChange C Q P k) (C.sobolevChange D P Q k) := by
  intro f
  have h := congrArg (fun L : C.SobolevSpace P k →L[ℂ] C.SobolevSpace P k ↦ L f)
    (C.sobolevChange_comp D P Q C P k)
  rw [C.sobolevChange_self P k] at h
  exact h

def sobolevChoiceEquiv (k : ℕ) : C.SobolevSpace P k ≃L[ℂ] D.SobolevSpace Q k where
  toLinearEquiv :=
    { (C.sobolevChange D P Q k).toLinearMap with
      invFun := D.sobolevChange C Q P k
      left_inv := C.sobolevChange_left_inverse D P Q k
      right_inv := D.sobolevChange_left_inverse C Q P k }
  continuous_toFun := (C.sobolevChange D P Q k).continuous
  continuous_invFun := (D.sobolevChange C Q P k).continuous

theorem sobolevChoiceEquiv_inclusion (k : ℕ) (f : C.compatible) :
    C.sobolevChoiceEquiv D P Q k (C.sobolevInclusion P k f)=
      D.sobolevInclusion Q k (C.changeCover D f) := C.sobolevChange_inclusion D P Q k f

theorem sobolevChoiceEquiv_symm (k : ℕ) :
    (C.sobolevChoiceEquiv D P Q k).symm=D.sobolevChoiceEquiv C Q P k := by
  apply ContinuousLinearEquiv.ext
  rfl

theorem sobolevChange_lower {k l : ℕ} (hkl : k ≤ l) :
    (D.sobolevLower Q hkl).comp (C.sobolevChange D P Q l)=
      (C.sobolevChange D P Q k).comp (C.sobolevLower P hkl) := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P l).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  simp only [ContinuousLinearMap.comp_apply,sobolevChange_inclusion,sobolevLower_inclusion]

theorem sobolev_norm_equivalent (k : ℕ) :
    ∃ c d : ℝ,0 < c ∧ 0 < d ∧ ∀ f : C.compatible,
      ‖D.sobolevInclusion Q k (C.changeCover D f)‖ ≤ c * ‖C.sobolevInclusion P k f‖ ∧
      ‖C.sobolevInclusion P k f‖ ≤ d * ‖D.sobolevInclusion Q k (C.changeCover D f)‖ := by
  obtain ⟨c,hc,hC⟩ := C.sobolev_norm_change_bound D P Q k
  obtain ⟨d,hd,hD⟩ := D.sobolev_norm_change_bound C Q P k
  refine ⟨c+1,d+1,by positivity,by positivity,?_⟩
  intro f
  have he : D.changeCover C (C.changeCover D f)=f := by
    apply C.glue_injective
    rw [D.changeCover_preserves_section C,C.changeCover_preserves_section D]
  have h := hD (C.changeCover D f)
  rw [he] at h
  constructor
  · exact (hC f).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end ANNS.SmoothBundle.CoordinateCover
