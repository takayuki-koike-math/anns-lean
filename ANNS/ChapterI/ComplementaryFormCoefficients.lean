module

public import ANNS.ChapterI.ExteriorPairing
public import ANNS.ChapterI.OrientedTopFormIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fintype

/-! # Complementary forms extract the actual coefficients of a vector-valued form

The test form is the determinant of the complementary coordinate projection,
multiplied by a complex-linear functional. The shuffle sum collapses to its
identity coset. This supplies the algebraic part of the local argument in I.8.19.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Function Set TensorProduct

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)

def rightProjection : E →ₗ[ℝ] (κ → ℝ) :=
  LinearMap.pi (fun j ↦ b.coord (Sum.inr j))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem rightProjection_inl (i : ι) : rightProjection b (b (Sum.inl i)) = 0 := by
  ext j
  simp [rightProjection,Module.Basis.coord_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem rightProjection_inr (j : κ) :
    rightProjection b (b (Sum.inr j)) = Pi.single j 1 := by
  ext k
  by_cases h : j=k
  · subst k; simp [rightProjection,Module.Basis.coord_apply]
  · simp [rightProjection,Module.Basis.coord_apply,h]

def complementaryAlgebraic (ℓ : F →L[ℂ] ℂ) : E [⋀^κ]→ₗ[ℝ] (F →L[ℂ] ℂ) :=
  ((Pi.basisFun ℝ κ).det.compLinearMap (rightProjection b)).smulRight ℓ

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [Fintype ι] [DecidableEq ι] in
theorem complementaryAlgebraic_apply (ℓ : F →L[ℂ] ℂ) (v : κ → E) :
    complementaryAlgebraic b ℓ v =
      (Pi.basisFun ℝ κ).det (rightProjection b ∘ v) • ℓ := rfl

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [Fintype ι] [DecidableEq ι] in
theorem complementaryAlgebraic_on_right (ℓ : F →L[ℂ] ℂ) :
    complementaryAlgebraic b ℓ (b ∘ Sum.inr) = ℓ := by
  rw [complementaryAlgebraic_apply]
  have h : rightProjection b ∘ (b ∘ Sum.inr) = Pi.basisFun ℝ κ := by
    ext j k
    simp [rightProjection_inr,Pi.basisFun_apply]
  rw [h,Module.Basis.det_self,one_smul]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [Fintype ι] [DecidableEq ι] in
theorem complementaryAlgebraic_zero_of_left (ℓ : F →L[ℂ] ℂ) (v : κ → E)
    (j : κ) (i : ι) (hv : v j = b (Sum.inl i)) :
    complementaryAlgebraic b ℓ v = 0 := by
  rw [complementaryAlgebraic_apply]
  have h : (Pi.basisFun ℝ κ).det (rightProjection b ∘ v) = 0 :=
    ((Pi.basisFun ℝ κ).det).map_coord_zero j (by simp [hv,rightProjection_inl])
  rw [h]
  exact zero_smul ℝ ℓ

variable [FiniteDimensional ℝ E]

def complementaryForm (ℓ : F →L[ℂ] ℂ) : Form E (F →L[ℂ] ℂ) κ where
  toAlternatingMap := complementaryAlgebraic b ℓ
  cont := by
    change Continuous (fun v : κ → E ↦
      (Pi.basisFun ℝ κ).det (rightProjection b ∘ v) • ℓ)
    have hd : Continuous (fun v : κ → E ↦
        (Pi.basisFun ℝ κ).det (rightProjection b ∘ v)) := by
      simp only [Module.Basis.det_apply]
      apply Continuous.matrix_det
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      change Continuous (fun v : κ → E ↦ rightProjection b (v j) i)
      exact ((LinearMap.proj i).comp (rightProjection b)).continuous_of_finiteDimensional.comp
        (continuous_apply j)
    exact hd.smul continuous_const

theorem wedge_complementaryForm (a : Form E F ι) (ℓ : F →L[ℂ] ℂ) :
    wedgeAlgebraic a (complementaryForm b ℓ) b = ℓ (a (b ∘ Sum.inl)) := by
  classical
  unfold wedgeAlgebraic
  rw [LinearMap.compAlternatingMap_apply,AlternatingMap.domCoprod_apply,sum_apply,map_sum]
  let q₀ : Equiv.Perm.ModSumCongr ι κ := Quotient.mk'' (1 : Equiv.Perm (ι ⊕ κ))
  rw [Finset.sum_eq_single q₀]
  · simp only [q₀,AlternatingMap.domCoprod.summand_mk'',
      MultilinearMap.domDomCongr_apply,MultilinearMap.domCoprod_apply,
      Equiv.Perm.sign_one,one_smul,
      Equiv.Perm.one_apply]
    change dualTensorPairing (a (b ∘ Sum.inl) ⊗ₜ[ℝ]
      complementaryAlgebraic b ℓ (b ∘ Sum.inr)) = _
    rw [complementaryAlgebraic_on_right]
    simp [dualTensorPairing]
  · intro q _ hq
    induction q using Quotient.inductionOn' with | _ σ
    have hx : ∃ j : κ,∃ i : ι,σ (Sum.inr j)=Sum.inl i := by
      by_contra hn
      have hm : MapsTo σ (range Sum.inr) (range Sum.inr) := by
        rintro _ ⟨j,rfl⟩
        cases h : σ (Sum.inr j) with
        | inl i => exact (hn ⟨j,i,h⟩).elim
        | inr k => exact ⟨k,rfl⟩
      have hmem := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
        ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr σ).mpr hm)
      apply hq
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      simpa using (Subgroup.inv_mem _ hmem)
    obtain ⟨j,i,hji⟩ := hx
    rw [AlternatingMap.domCoprod.summand_mk'']
    simp only [smul_apply,MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply]
    have hz := complementaryAlgebraic_zero_of_left b ℓ
      (fun j ↦ b (σ (Sum.inr j))) j i (congrArg b hji)
    change dualTensorPairing (Equiv.Perm.sign σ •
      (a (fun i ↦ b (σ (Sum.inl i))) ⊗ₜ[ℝ]
        complementaryAlgebraic b ℓ (fun j ↦ b (σ (Sum.inr j))))) = 0
    rw [hz,TensorProduct.tmul_zero,smul_zero,map_zero]
  · simp

end ANNS.ExteriorPairing
