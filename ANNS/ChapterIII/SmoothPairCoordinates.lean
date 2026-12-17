module

public import ANNS.ChapterIII.SmoothConjugate

/-! # ANNS III.2.18. Smooth tensor products in the finite-dimensional coordinate model. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open scoped TensorProduct ComplexConjugate

namespace SmoothCoordinates

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {h : A.Pure n} (C : SmoothCoordinates h V r) (D : SmoothCoordinates h W s)

def pack (r s : ℕ) : (H r ⊗[ℂ] H s) ≃ₗ[ℂ] H (r*s) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_tensorProduct,Module.finrank_fin_fun,Module.finrank_fin_fun,
      Module.finrank_fin_fun])

def pair (r s : ℕ) : H r →L[ℂ] H s →L[ℂ] H (r*s) :=
  LinearMap.toContinuousLinearMap {
    toFun u := ((pack r s).toLinearMap.comp (TensorProduct.mk ℂ _ _ u)).toContinuousLinearMap
    map_add' u v := ContinuousLinearMap.ext fun w ↦ by
      change pack r s ((u+v) ⊗ₜ[ℂ] w) = pack r s (u ⊗ₜ[ℂ] w) + pack r s (v ⊗ₜ[ℂ] w)
      rw [TensorProduct.add_tmul,map_add]
    map_smul' a u := ContinuousLinearMap.ext fun w ↦ by
      change pack r s ((a • u) ⊗ₜ[ℂ] w) = a • pack r s (u ⊗ₜ[ℂ] w)
      rw [← TensorProduct.smul_tmul',map_smul] }

theorem pair_smooth {H' : Type} [NormedAddCommGroup H'] [NormedSpace ℝ H']
    [ChartedSpace H' X] {u : X → H r} {v : X → H s}
    (hu : ContMDiffAt 𝓘(ℝ,H') 𝓘(ℝ,H r) ∞ u x)
    (hv : ContMDiffAt 𝓘(ℝ,H') 𝓘(ℝ,H s) ∞ v x) :
    ContMDiffAt 𝓘(ℝ,H') 𝓘(ℝ,H (r*s)) ∞ (fun z ↦ pack r s (u z ⊗ₜ[ℂ] v z)) x :=
  ((ContinuousLinearMap.restrictScalarsL ℂ (H s) (H (r*s)) ℝ ℝ).contMDiff.contMDiffAt.comp x
    (((pair r s).restrictScalars ℝ).contMDiff.contMDiffAt.comp x hu)).clm_apply hv

theorem tensor_smooth (i j : C.I) (k l : D.I)
    (hi : x ∈ C.U i) (hj : x ∈ C.U j) (hk : x ∈ D.U k) (hl : x ∈ D.U l)
    (v : H r ⊗[ℂ] H s) :
    letI := h.charted
    ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H (r*s)) ∞ (fun z ↦ pack r s
      (TensorProduct.map (C.read j z) (D.read l z)
        (TensorProduct.map (C.write i z) (D.write k z) v))) x := by
  let := h.charted
  induction v using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [TensorProduct.map_tmul]
    exact pair_smooth (C.smooth i j _ hi hj u) (D.smooth k l _ hk hl v)
  | add _ _ hu hv =>
    simp only [map_add]
    exact hu.add hv

end SmoothCoordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
