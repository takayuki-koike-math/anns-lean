module

public import ANNS.ChapterI.ManifoldSimplexCurrents
public import ANNS.ChapterI.SimplexPathReversal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The one-dimensional Stokes integral, towards I.8.22

The actual manifold path current of a one-form equal to the differential of
a smooth function is the endpoint difference. The equality with the differential
is a pointwise statement about the actual `mfderiv`, not a Stokes assumption.
The general exterior-derivative operator and higher-dimensional Stokes theorem
are separate remaining work.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldSimplexCurrents

theorem simplex_one_integral (F : (Fin 1 → ℝ) → ℂ) :
    (∫ x in SimplexCurrents.simplex 1,F x)=∫ t in (0 : ℝ)..1,F (fun _ ↦ t) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hp : e.symm ⁻¹' SimplexCurrents.simplex 1=Icc (0 : ℝ) 1 := by
    ext t
    exact SmoothSimplexCurrents.simplex_one (fun _ ↦ t)
  have H := (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm
  have h := H.setIntegral_preimage_emb e.symm.measurableEmbedding F (SimplexCurrents.simplex 1)
  rw [hp] at h
  rw [← h,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  rfl

theorem simplex_one_integral_fderiv (F : (Fin 1 → ℝ) → ℂ) {U : Set (Fin 1 → ℝ)}
    (hU : IsOpen U) (hFU : ContDiffOn ℝ ∞ F U) (hKU : SimplexCurrents.simplex 1 ⊆ U) :
    (∫ x in SimplexCurrents.simplex 1,fderiv ℝ F x (fun _ ↦ 1))=F 1-F 0 := by
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (fun _ : Fin 1 ↦ t) ∈ U :=
    hKU ((SmoothSimplexCurrents.simplex_one _).mpr ht)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ F (fun _ : Fin 1 ↦ t))
        (fderiv ℝ F (fun _ ↦ t) (fun _ ↦ 1)) t := by
    have hF := (hFU.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hmem ht))
    let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    exact hF.hasFDerivAt.comp_hasDerivAt t L.hasFDerivAt.hasDerivAt
  have hc : ContinuousOn (fun t : ℝ ↦ fderiv ℝ F (fun _ : Fin 1 ↦ t) (fun _ ↦ 1)) (Icc 0 1) :=
    ((hFU.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).comp
      (by fun_prop) (fun t ht ↦ hmem ht)
  rw [simplex_one_integral]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (hc.intervalIntegrable_of_Icc zero_le_one)

open SmoothBundle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldPathStokesModelAdd : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin 1)) := inferInstance
local instance instManifoldPathStokesModelComplex : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin 1)) := inferInstance
local instance instManifoldPathStokesModelReal : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin 1)) := inferInstance
local instance instManifoldPathStokesFiber : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin 1) x) := fun _ ↦ inferInstance

theorem current_eq_endpoint_difference (σ : NearSimplex E M 1) (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g) (f : SmoothForms (m := 1) A)
    (hfg : ∀ x v,scalarForm A f x v=mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x (v 0)) :
    current A σ f=g (σ.map 1)-g (σ.map 0) := by
  have hcomp : ContDiffOn ℝ ∞ (g ∘ σ.map) σ.neighborhood :=
    (hg.comp_contMDiffOn σ.smooth).contDiffOn
  rw [current_apply]
  calc
    _ = ∫ x in SimplexCurrents.simplex 1,fderiv ℝ (g ∘ σ.map) x (fun _ ↦ 1) := by
      apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact 1).measurableSet
      intro x hx
      dsimp only
      rw [hfg]
      have hσ := σ.smooth.contMDiffAt (σ.isOpen.mem_nhds (σ.contains hx))
      have hd := mfderiv_comp x ((hg.mdifferentiable (by simp)) (σ.map x))
        (hσ.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hd
      have he := congrArg (fun L ↦ L (fun _ : Fin 1 ↦ (1 : ℝ))) hd
      change fderiv ℝ (g ∘ σ.map) x (fun _ ↦ 1)=
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g (σ.map x)
          (mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,E) σ.map x (fun _ ↦ 1)) at he
      have hp : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)=(fun _ : Fin 1 ↦ (1 : ℝ)) := by
        funext i
        have hi : i=0 := Subsingleton.elim _ _
        simp [hi]
      rw [hp]
      exact he.symm
    _ = _ := simplex_one_integral_fderiv (g ∘ σ.map) σ.isOpen hcomp σ.contains

theorem closed_path_current_eq_zero (σ : NearSimplex E M 1) (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g) (f : SmoothForms (m := 1) A)
    (hfg : ∀ x v,scalarForm A f x v=mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x (v 0))
    (hclosed : σ.map 1=σ.map 0) : current A σ f=0 := by
  rw [current_eq_endpoint_difference A σ g hg f hfg,hclosed,sub_self]

theorem chainCurrent_eq_endpoint_sum (s : NearSimplex E M 1 →₀ ℂ) (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g) (f : SmoothForms (m := 1) A)
    (hfg : ∀ x v,scalarForm A f x v=mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x (v 0)) :
    chainCurrent A s f=s.sum (fun σ z ↦ z • (g (σ.map 1)-g (σ.map 0))) := by
  classical
  simp only [chainCurrent,Finsupp.linearCombination_apply,Finsupp.sum,sum_apply,smul_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [current_eq_endpoint_difference A σ g hg f hfg]

end ANNS.ManifoldSimplexCurrents
