module

public import ANNS.ChapterI.DifferentialSobolevBounds
public import ANNS.ChapterI.SobolevChoiceEquivalence

/-! # The Sobolev extension of a differential operator

The actual differential operator extends uniquely from smooth sections to
the Hilbert completions, losing at most its differential order. The map
commutes with lowering regularity and with changes of cover and partition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

def differentialSobolevPre (k : ℕ) :
    C.SobolevPreHilbert P (k+m) →L[ℂ] C.SobolevPreHilbert P k :=
  ((C.sobolevSection P k).comp (Q.map.comp
    (C.sobolevSectionEquiv P (k+m)).symm.toLinearMap)).mkContinuous
      (C.differentialSobolev_bound P Q k).choose (by
        intro f
        obtain ⟨s,rfl⟩ := (C.sobolevSectionEquiv P (k+m)).surjective f
        simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
        change ‖C.sobolevJetLM P k (Q.map s)‖ ≤
          (C.differentialSobolev_bound P Q k).choose * ‖C.sobolevJetLM P (k+m) s‖
        simpa only [sobolev_norm_eq] using (C.differentialSobolev_bound P Q k).choose_spec.2 s)

def differentialSobolev (k : ℕ) : C.SobolevSpace P (k+m) →L[ℂ] C.SobolevSpace P k :=
  (C.differentialSobolevPre P Q k).completion

theorem differentialSobolev_inclusion (k : ℕ) (f : C.compatible) :
    C.differentialSobolev P Q k (C.sobolevInclusion P (k+m) f)=
      C.sobolevInclusion P k (Q.map f) := by
  change (C.differentialSobolevPre P Q k).completion ↑(C.sobolevSection P (k+m) f)=
    ↑(C.sobolevSection P k (Q.map f))
  rw [ContinuousLinearMap.completion_apply_coe]
  congr 1
  change C.sobolevSection P k (Q.map
    ((C.sobolevSectionEquiv P (k+m)).symm (C.sobolevSectionEquiv P (k+m) f)))=_
  rw [LinearEquiv.symm_apply_apply]

theorem differentialSobolev_unique (k : ℕ)
    (L : C.SobolevSpace P (k+m) →L[ℂ] C.SobolevSpace P k)
    (hL : ∀ f : C.compatible,L (C.sobolevInclusion P (k+m) f)=C.sobolevInclusion P k (Q.map f)) :
    L=C.differentialSobolev P Q k := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P (k+m)).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  rw [hL,C.differentialSobolev_inclusion P Q k]

theorem differentialSobolev_lower {k l : ℕ} (hkl : k ≤ l) :
    (C.sobolevLower P hkl).comp (C.differentialSobolev P Q l)=
      (C.differentialSobolev P Q k).comp (C.sobolevLower P (Nat.add_le_add_right hkl m)) := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P (l+m)).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  simp only [ContinuousLinearMap.comp_apply,differentialSobolev_inclusion,sobolevLower_inclusion]

variable (D : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (D.chart j).source))
    (S : D.DifferentialOperator m)

theorem differentialSobolev_change (k : ℕ)
    (hQS : ∀ f : C.compatible,D.glue (S.map (C.changeCover D f))=C.glue (Q.map f)) :
    (C.sobolevChange D P R k).comp (C.differentialSobolev P Q k)=
      (D.differentialSobolev R S k).comp (C.sobolevChange D P R (k+m)) := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P (k+m)).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  simp only [ContinuousLinearMap.comp_apply,differentialSobolev_inclusion,sobolevChange_inclusion]
  congr 1
  apply D.glue_injective
  rw [C.changeCover_preserves_section D,hQS]

end ANNS.SmoothBundle.CoordinateCover
