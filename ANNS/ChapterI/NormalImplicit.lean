module

public import ANNS.ChapterI.NativeExponentialDerivative

/-! # I.8.4. A simultaneous inverse for the orthogonality equations and the exponential map -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def augmented (T : F → E →L[ℝ] Dual F) (a : F → E) (f : E × E → E) (z : F × E) :
    Dual F × E := (T z.1 z.2, f (a z.1,z.2))

variable {T : F → E →L[ℝ] Dual F} {a : F → E} {f : E × E → E} {x : F}

theorem augmented_smooth {z : F × E} (hT : ContDiffAt ℝ ∞ T z.1)
    (ha : ContDiffAt ℝ ∞ a z.1) (hf : ContDiffAt ℝ ∞ f (a z.1,z.2)) :
    ContDiffAt ℝ ∞ (augmented T a f) z :=
  ((hT.comp z contDiffAt_fst).clm_apply contDiffAt_snd).prodMk
    (hf.comp z ((ha.comp z contDiffAt_fst).prodMk contDiffAt_snd))

theorem augmented_derivative (hT : ContDiffAt ℝ ∞ T x)
    (ha : ContDiffAt ℝ ∞ a x) (hf : ContDiffAt ℝ ∞ f (a x,0))
    (hd : ∀ w, fderiv ℝ f (a x,0) w=w.1+w.2) (u : F × E) :
    fderiv ℝ (augmented T a f) (x,0) u=(T x u.2, fderiv ℝ a x u.1+u.2) := by
  let z : F × E := (x,0)
  have h₁ := (ContinuousLinearMap.fst ℝ F E).hasFDerivAt (x:=z)
  have h₂ := (ContinuousLinearMap.snd ℝ F E).hasFDerivAt (x:=z)
  have h₃ := ((hT.differentiableAt (by simp)).hasFDerivAt.comp z h₁).clm_apply h₂
  have h₄ := (hf.differentiableAt (by simp)).hasFDerivAt.comp z
    (((ha.differentiableAt (by simp)).hasFDerivAt.comp z h₁).prodMk h₂)
  have hh : fderiv ℝ (augmented T a f) (x,0)=_ := (h₃.prodMk h₄).fderiv
  rw [hh]
  apply Prod.ext
  · change T x u.2+fderiv ℝ T x u.1 0=T x u.2
    rw [map_zero,add_zero]
  · exact hd (fderiv ℝ a x u.1,u.2)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]

theorem augmented_invertible (hT : ContDiffAt ℝ ∞ T x)
    (ha : ContDiffAt ℝ ∞ a x) (hf : ContDiffAt ℝ ∞ f (a x,0))
    (hd : ∀ w, fderiv ℝ f (a x,0) w=w.1+w.2)
    (hi : Injective ((T x).comp (fderiv ℝ a x))) :
    (fderiv ℝ (augmented T a f) (x,0)).IsInvertible := by
  let L := fderiv ℝ (augmented T a f) (x,0)
  have hin : Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change fderiv ℝ (augmented T a f) (x,0) u=0 at hu
    rw [augmented_derivative hT ha hf hd] at hu
    have h₁ : T x u.2=0 := congrArg Prod.fst hu
    have h₂ : fderiv ℝ a x u.1 + u.2=0 := congrArg Prod.snd hu
    have h₃ : u.1=0 := by
      apply hi
      rw [map_zero,ContinuousLinearMap.comp_apply,eq_neg_of_add_eq_zero_left h₂,
        map_neg,h₁,neg_zero]
    rw [h₃,map_zero,zero_add] at h₂
    exact Prod.ext h₃ h₂
  let e : Dual F ≃ₗ[ℝ] Module.Dual ℝ F := LinearMap.toContinuousLinearMap.symm
  have hr : Module.finrank ℝ (F × E)=Module.finrank ℝ (Dual F × E) := by
    rw [Module.finrank_prod,Module.finrank_prod,e.finrank_eq,Subspace.dual_finrank_eq]
  have hb : Bijective L.toLinearMap :=
    ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hin⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

end ANNS.NormalTube
