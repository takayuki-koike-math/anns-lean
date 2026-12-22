module

public import ANNS.ChapterIII.TensorStokes
public import ANNS.ChapterIII.SiuTheorem
public import ANNS.ChapterIII.GeneralOneOnePotentials

/-! # ANNS III.2.103, 118. A row test of every complex direction detects a bidimensional functional -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open TensorProduct
variable {T : Field (Test Ω) n →ₗ[ℂ] ℂ}


open ComplexGeometry.AnalyticGeometry.Integration.Lelong
open Plurisubharmonic.Representation
open MeasureTheory

namespace Localization

theorem no_silent_rows (hn : 0 < n)
    (ℓ : Alg n →ₗ[ℂ] ℂ) (D : Current Ω)
    (ht : ∀ (j k : ℕ), (n-1,n-1) ≠ (j,k) →
      ∀ (r : Fin j → H n) (s : Fin k → H n),ℓ (word .hol r * word .anti s) = 0)
    (hp : ∀ β : H n ≃L[ℂ] ℂ × H (n-1),ℓ (test (projRows β)) = 0) :
    ∀ φ : Test Ω,∀ w : Alg n,D φ * ℓ w = 0 := by
  let L : Field (Test Ω) n →ₗ[ℂ] ℂ :=
    lift ((LinearMap.mul ℂ ℂ).compl₁₂ D.toLinearMap ℓ)
  have formula (φ : Test Ω) (w : Alg n) : L (φ ⊗ₜ[ℂ] w) = D φ * ℓ w := rfl
  have hc : IsCurrent L := fun w ↦ D.continuous.mul (continuous_const (y := ℓ w))
  have hb : Bidimension (n-1) (n-1) L := by
    intro j k h θ hθ
    induction hθ using Submodule.span_induction with
    | mem _ h' =>
      obtain ⟨φ,r,s,rfl⟩ := h'
      rw [formula,ht j k h,mul_zero]
    | zero => exact map_zero L
    | add _ _ _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | smul _ _ _ he => rw [map_smul,he,smul_zero]
  have hm := reconstruct_type hc hb
  rw [show n-(n-1) = 1 by omega] at hm
  have he : reconstruct hc = 0 := by
    apply rowAction_separates hm (Submodule.zero_mem _)
    intro β φ
    rw [rowAction,rowAction,rowTest_const,action_reconstruct,formula,
      hp,mul_zero,map_zero]
    rfl
  intro φ w
  rw [← formula,← action_reconstruct hc,he,map_zero]
  rfl

theorem measure_continuous {g : Test Ω → ℂ} (h : IsPositiveMeasure Ω g) :
    Continuous g := by
  obtain ⟨μ,hμ,e⟩ := h
  have he : g = regular μ Ω (fun _ ↦ 1) := by
    funext ψ
    rw [e,regular_apply μ hμ]
    simp
  rw [he]
  exact ContinuousLinearMap.continuous _

def good (T : Field (Test Ω) n →ₗ[ℂ] ℂ) : Submodule ℂ (Alg n) where
  carrier := {w | Continuous fun φ : Test Ω ↦ T (φ ⊗ₜ[ℂ] w)}
  zero_mem' := by simp; exact continuous_const
  add_mem' := by
    intro u v hu hv
    simp only [mem_ofPred_eq,tmul_add,map_add] at *
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    simp only [mem_ofPred_eq,tmul_smul,map_smul] at *
    exact (continuous_const (y := c)).smul hu

theorem automatic (hn : 0 < n) (ht : Bidimension (n-1) (n-1) T)
    (hr : ∀ β : H n ≃L[ℂ] ℂ × H (n-1),
      IsPositiveMeasure Ω (fun φ ↦ T (φ ⊗ₜ[ℂ] test (projRows β)))) : IsCurrent T := by
  by_cases h : ∃ φ : Test Ω,∃ z,φ z ≠ 0
  · obtain ⟨φ,z,hz⟩ := h
    suffices good T = ⊤ from fun w ↦ (show w ∈ good T from by rw [this]; trivial)
    by_contra h'
    obtain ⟨ℓ,hℓ,hle⟩ := Submodule.exists_le_ker_of_lt_top (good T) (lt_top_iff_ne_top.mpr h')
    let D := regular (Measure.dirac z) Ω (fun _ ↦ 1)
    have hD : D φ ≠ 0 := by
      have hloc : LocallyIntegrableOn (fun _ ↦ (1:ℂ)) Ω (Measure.dirac z) :=
        continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet
      simpa [D,regular_apply _ hloc] using hz
    apply hℓ
    apply LinearMap.ext
    intro w
    refine (mul_eq_zero.mp (no_silent_rows hn ℓ D ?_ ?_ φ w)).resolve_left hD
    · intro j k hj r s
      apply hle
      change Continuous fun ψ : Test Ω ↦ T (ψ ⊗ₜ[ℂ] (word .hol r * word .anti s))
      exact continuous_const.congr fun ψ ↦ (ht hj _ (pure_mem ψ r s)).symm
    intro β
    exact hle (show test (projRows β) ∈ good T from measure_continuous (hr β))
  intro w
  push Not at h
  have he (φ : Test Ω) : φ = 0 := TestFunction.ext (h φ)
  exact continuous_const.congr fun φ ↦ congrArg (fun ψ : Test Ω ↦ T (ψ ⊗ₜ[ℂ] w)) (he φ).symm

end Localization

end ANNS.ChapterIII.Bidegree.Frame
