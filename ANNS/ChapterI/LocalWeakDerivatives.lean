module

public import ANNS.ChapterI.LocalWirtingerRegularity

/-! # I.8.39: actual local real and complex weak derivatives

An H1 representative gives L2 representatives of every real directional
derivative and every holomorphic Wirtinger derivative on the original set.
All statements use the defining test integrals for the original function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution LineDeriv
open scoped SchwartzMap

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger

variable {F : Type*} [NormedAddCommGroup F]
section normed
variable [NormedSpace ℂ F]

theorem integral_test_congr {n : ℕ} {U : Set (Space n)} (hU : MeasurableSet U)
    {f g : Space n → F} (hfg : f=ᵐ[volume.restrict U] g)
    (φ : Space n → ℂ) (hs : tsupport φ ⊆ U) :
    ∫ x,φ x • f x=∫ x,φ x • g x := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hU).mp hfg] with x hx
  by_cases hxU : x ∈ U
  · rw [hx hxU]
  · have hzero : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hs h))
    simp only [hzero,zero_smul]

def HasLineDerivOn {n : ℕ} (U : Set (Space n)) (f g : Space n → F) (v : Space n) : Prop :=
  ∀ φ : 𝓢(Space n,ℂ),HasCompactSupport (φ : Space n → ℂ) →
    tsupport (φ : Space n → ℂ) ⊆ U →
      ∫ x,φ x • g x = -∫ x,lineDerivOp v φ x • f x

def HasDelOn {n : ℕ} (U : Set (Space n)) (f g : Space n → F) (j : Fin n) : Prop :=
  ∀ φ : 𝓢(Space n,ℂ),HasCompactSupport (φ : Space n → ℂ) →
    tsupport (φ : Space n → ℂ) ⊆ U →
      ∫ x,φ x • g x = -∫ x,WirtingerEnergy.del j φ x • f x

theorem del_test {n : ℕ} (j : Fin n) (T : 𝓢'(Space n,F)) (φ : 𝓢(Space n,ℂ)) :
    WirtingerSobolev.del j T φ = -T (WirtingerEnergy.del j φ) := by
  simp only [WirtingerSobolev.del,WirtingerEnergy.del,smul_apply,sub_apply,
    lineDerivOp_apply_apply,map_smul,map_sub,map_neg]
  module

theorem del_tsupport {n : ℕ} (j : Fin n) (φ : 𝓢(Space n,ℂ)) :
    tsupport (WirtingerEnergy.del j φ : Space n → ℂ) ⊆ tsupport (φ : Space n → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  simp only [WirtingerEnergy.del,smul_apply,sub_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv,fderiv_of_notMem_tsupport ℝ h,
    zero_apply,smul_zero,sub_zero]

end normed
variable [InnerProductSpace ℂ F] [CompleteSpace F]

theorem h1_lineDeriv_on {n : ℕ} {U : Set (Space n)} (hU : MeasurableSet U)
    {f : Space n → F} (u : Lp F 2 (volume : Measure (Space n)))
    (hu : MemSobolev 1 2 (Lp.toTemperedDistributionCLM F volume 2 u))
    (he : (u : Space n → F)=ᵐ[volume.restrict U] f) (v : Space n) :
    ∃ g : Space n → F,MemLp g 2 (volume.restrict U) ∧ HasLineDerivOn U f g v := by
  have hd : MemSobolev 0 2 (lineDerivOp v (Lp.toTemperedDistributionCLM F volume 2 u)) :=
    by simpa using hu.lineDerivOp (m := v)
  obtain ⟨g,hg⟩ := memSobolev_zero_iff.mp hd
  refine ⟨g,(Lp.memLp g).mono_measure Measure.restrict_le_self,?_⟩
  intro φ _ hs
  have h := congrArg (fun T : 𝓢'(Space n,F) ↦ T φ) hg
  simp only [Lp.toTemperedDistributionCLM_apply,lineDerivOp_apply_apply,map_neg,
    Lp.toTemperedDistribution_apply] at h
  have hfun : (lineDerivOp v φ : Space n → ℂ)=(fun x ↦ fderiv ℝ φ x v) :=
    funext (fun _ ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _)
  have ht : tsupport (lineDerivOp v φ : Space n → ℂ) ⊆ tsupport (φ : Space n → ℂ) := by
    rw [hfun]
    exact tsupport_fderiv_apply_subset ℝ v
  rw [integral_test_congr hU he _ (ht.trans hs)] at h
  exact h.symm

theorem h1_del_on {n : ℕ} {U : Set (Space n)} (hU : MeasurableSet U)
    {f : Space n → F} (u : Lp F 2 (volume : Measure (Space n)))
    (hu : MemSobolev 1 2 (Lp.toTemperedDistributionCLM F volume 2 u))
    (he : (u : Space n → F)=ᵐ[volume.restrict U] f) (j : Fin n) :
    ∃ g : Space n → F,MemLp g 2 (volume.restrict U) ∧ HasDelOn U f g j := by
  have hd : MemSobolev 0 2 (WirtingerSobolev.del j (Lp.toTemperedDistributionCLM F volume 2 u)) :=
    by simpa using WirtingerSobolev.sobolev_del hu j
  obtain ⟨g,hg⟩ := memSobolev_zero_iff.mp hd
  refine ⟨g,(Lp.memLp g).mono_measure Measure.restrict_le_self,?_⟩
  intro φ _ hs
  have h := congrArg (fun T : 𝓢'(Space n,F) ↦ T φ) hg
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply,del_test] at h
  rw [integral_test_congr hU he _ ((del_tsupport j φ).trans hs)] at h
  exact h.symm

theorem local_del_l2 {n : ℕ} {Ω U : Set (Space n)}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω) {f : Space n → F}
    (hf : LocalLp.On f 2 volume Ω) (g : Fin n → Space n → F)
    (hg : ∀ j,LocalLp.On (g j) 2 volume Ω) (hw : ∀ j,HasDbarOn Ω f (g j) j)
    (j : Fin n) :
    ∃ v : Space n → F,MemLp v 2 (volume.restrict U) ∧ HasDelOn U f v j := by
  obtain ⟨u,hu,he⟩ := exists_h1_on hΩ hU hK hUΩ hf g hg hw
  exact h1_del_on hU u hu he j

end ANNS.LocalWeakWirtinger
