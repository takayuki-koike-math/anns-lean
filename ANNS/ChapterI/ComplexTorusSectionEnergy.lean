module

public import ANNS.ChapterI.ComplexTorusMetricIntegral
public import ANNS.ChapterI.SmoothBundleSections

/-! # I.8.38(iii) for native sections, standard Hermitian metric and atlas integration

The line bundle is the actual trivial complex bundle. Its smooth sections
are identified pointwise with native smooth functions. The L2 pairing is
defined by the existing oriented atlas integral, with the standard fiber
Hermitian pairing; the flat chart density is one. Its agreement with Haar
L2 and the factor-four energy formula are proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open Set Function MeasureTheory Topology TopologicalSpace Bundle
open scoped ContDiff Manifold ComplexConjugate

namespace ANNS.ComplexTorusNative
open WeakWirtinger
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev LineBundle (n : ℕ) := Bundle.Trivial (TorusL2.Torus (2*n)) ℂ
abbrev SmoothSection (n : ℕ) := ContMDiffSection 𝓘(ℝ,Space n) ℂ ∞ (LineBundle n)

def sectionEquiv (n : ℕ) : SmoothFunction n ≃ SmoothSection n where
  toFun f := ⟨f,by
    intro x
    exact (Bundle.contMDiffAt_section_iff x).mpr (f.property x)⟩
  invFun s := ⟨s,by
    intro x
    exact (Bundle.contMDiffAt_section_iff x).mp (s.contMDiff x)⟩
  left_inv f := by rfl
  right_inv s := by rfl

theorem sectionEquiv_apply {n : ℕ} (f : SmoothFunction n) (x : TorusL2.Torus (2*n)) :
    sectionEquiv n f x=f x := rfl

def sectionDbar {n : ℕ} (j : Fin n) (s : SmoothSection n) : SmoothSection n :=
  sectionEquiv n (dbar j ((sectionEquiv n).symm s))

def sectionNegativeLaplacian {n : ℕ} (s : SmoothSection n) : SmoothSection n :=
  sectionEquiv n (negativeLaplacian ((sectionEquiv n).symm s))

def sectionL2Inner {n : ℕ} (s t : SmoothSection n) : ℂ :=
  metricAtlasIntegral (fun x ↦ s x*conj (t x))

def sectionL2NormSq {n : ℕ} (s : SmoothSection n) : ℝ := (sectionL2Inner s s).re

theorem sectionL2Inner_eq_haar {n : ℕ} (s t : SmoothSection n) :
    sectionL2Inner s t=∫ x,s x*conj (t x) ∂TorusL2.haar (2*n) :=
  metricAtlasIntegral_eq_haar _
    (((sectionEquiv n).symm s).property.continuous.mul ((sectionEquiv n).symm t).property.continuous.star)

theorem sectionL2Inner_eq_native {n : ℕ} (s t : SmoothSection n) :
    sectionL2Inner s t=Hilbert.innerANNS
      (toL2 n ((sectionEquiv n).symm s)) (toL2 n ((sectionEquiv n).symm t)) := by
  rw [sectionL2Inner_eq_haar]
  change _=inner ℂ
    (TorusSmooth.toL2 (2*n) ((smoothFunctionEquiv n).symm ((sectionEquiv n).symm t)))
    (TorusSmooth.toL2 (2*n) ((smoothFunctionEquiv n).symm ((sectionEquiv n).symm s)))
  rw [TorusSmooth.inner_toL2]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ mul_comm _ _)

theorem sectionL2NormSq_eq_norm_sq {n : ℕ} (s : SmoothSection n) :
    sectionL2NormSq s=‖toL2 n ((sectionEquiv n).symm s)‖^2 := by
  rw [sectionL2NormSq,sectionL2Inner_eq_native]
  simp only [Hilbert.innerANNS,inner_self_eq_norm_sq_to_K]
  norm_cast

theorem miniExercise_I_8_38_iii {n : ℕ} (s : SmoothSection n) :
    sectionL2Inner (sectionNegativeLaplacian s) s=
      (4 : ℂ)*∑ j : Fin n,((sectionL2NormSq (sectionDbar j s) : ℝ) : ℂ) := by
  rw [sectionL2Inner_eq_native]
  simp only [sectionL2NormSq_eq_norm_sq,sectionDbar,sectionNegativeLaplacian,Equiv.symm_apply_apply]
  exact energy_anns ((sectionEquiv n).symm s)

end ANNS.ComplexTorusNative
