module

public import ANNS.ChapterI.HodgeEnergy
public import ANNS.ChapterI.HodgeStrongEllipticity

/-! # ANNS I.8.61 — a compactly supported form is harmonic iff it is closed and coclosed
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
attribute [local instance] altNorm altComplex
variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable {A} (G : Geometry A)
variable [T2Space M] (Γ : Atlas A)

theorem harmonic_zero_iff (u : Forms A 0)
    (hu : (A.formCover (Fin 0)).TestOn univ u) :
    (laplacian G Γ 0).map u = 0 ↔ (derivative A Γ 0).map u = 0 := by
  constructor
  · intro h
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    let μ := A.coefficientCover.globalVolume
    have hμ : IsRiemannianVolume n μ := A.coefficientCover.globalVolume_spec
    let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
    let : μ.IsOpenPosMeasure := hμ.openPos
    apply (G.pair_pos μ ((derivative A Γ 0).test hu)).mp
    rw [← energy_zero G Γ hμ u u (.inl hu),h,G.pair_zero,Complex.zero_re]
  · intro h
    change (delta G Γ 0).map ((derivative A Γ 0).map u) = 0
    rw [h,map_zero]

theorem harmonic_iff (u : Forms A (p+1))
    (hu : (A.formCover (Fin (p+1))).TestOn univ u) :
    (laplacian G Γ (p+1)).map u = 0 ↔
      (derivative A Γ (p+1)).map u = 0 ∧ (delta G Γ p).map u = 0 := by
  constructor
  · intro h
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    let μ := A.coefficientCover.globalVolume
    have hμ : IsRiemannianVolume n μ := A.coefficientCover.globalVolume_spec
    let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
    let : μ.IsOpenPosMeasure := hμ.openPos
    have h₁ := (derivative A Γ (p+1)).test hu
    have h₂ := (delta G Γ p).test hu
    have he := congrArg Complex.re (energy G Γ hμ u u (.inl hu))
    rw [h,G.pair_zero,Complex.zero_re,Complex.add_re] at he
    exact (and_congr (G.pair_pos μ h₁) (G.pair_pos μ h₂)).mp
      ((add_eq_zero_iff_of_nonneg (G.pair_nonneg μ h₁) (G.pair_nonneg μ h₂)).mp he.symm)
  · rintro ⟨h,k⟩
    change (delta G Γ (p+1)).map ((derivative A Γ (p+1)).map u) +
      (derivative A Γ p).map ((delta G Γ p).map u) = 0
    rw [h,k,map_zero,map_zero,add_zero]

end ANNS.Hodge
