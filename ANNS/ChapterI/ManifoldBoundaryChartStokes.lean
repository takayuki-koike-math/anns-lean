module

public import ANNS.ChapterI.LocalHalfSpaceStokes
public import ANNS.ChapterI.ManifoldLocalStokes

/-! # Locally parametrized boundary Stokes with a general manifold target

The parametrization is smooth only near the compact carrier. Both integrals
use its actual tangent pullback, including the restricted boundary map and
the outward orientation. No global smooth parametrization is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative
open BoxFormStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    (σ : Model n → M) (η : Section (E := E) (M := M) n)
    {U : Set (Model n)} (hU : IsOpen U)
    (hσ : ContMDiffOn 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ σ U)

include hU hσ in
theorem local_boundary_pullback_coefficient (i : Fin (n+1)) (y : Fin n → ℝ)
    (hy : i.insertNth 0 y ∈ U) :
    faceCoefficient n i (pullback σ η (i.insertNth 0 y))=
      ((-1 : ℤ)^i.val) • pullback (σ ∘ i.insertNth (α := fun _ ↦ ℝ) 0) η y
        (fun j ↦ Pi.single j 1) := by
  have H := mfderiv_comp y ((hσ.mdifferentiableOn (by simp)).mdifferentiableAt (hU.mem_nhds hy))
    (((faceMap_smooth n i 0).differentiable (by simp)) y).mdifferentiableAt
  rw [mfderiv_eq_fderiv,faceMap_fderiv] at H
  change ((-1 : ℤ)^i.val) • η (σ (i.insertNth 0 y))
    (fun j ↦ mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) σ (i.insertNth 0 y) (frame n (i.succAbove j)))=_
  unfold pullback
  rw [H]
  apply congrArg (fun z : ℂ ↦ ((-1 : ℤ)^i.val) • z)
  apply congrArg (η (σ (i.insertNth 0 y)))
  funext j
  change mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) σ (i.insertNth 0 y) (frame n (i.succAbove j))=
    mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) σ (i.insertNth 0 y) (faceLinear n i (Pi.single j 1))
  rw [faceLinear_frame]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)

include hU hσ hη in
theorem local_halfSpace_pullback_stokes (i : Fin (n+1))
    {K : Set (Model n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hs : ∀ x ∈ U,x ∉ K → pullback σ η x=0) :
    (∫ x in U ∩ halfSpace i,pullback σ (d A η) x (frame n))=
      ((-1 : ℤ)^(i.val+1)) • ∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},
        pullback (σ ∘ i.insertNth (α := fun _ ↦ ℝ) 0) η y (fun j ↦ Pi.single j 1) := by
  have hV : MeasurableSet {y : Fin n → ℝ | i.insertNth 0 y ∈ U} :=
    hU.measurableSet.preimage (faceMap_smooth n i 0).continuous.measurable
  calc
    _=∫ x in U ∩ halfSpace i,extDeriv (pullback σ η) x (frame n) := by
      apply setIntegral_congr_fun (hU.measurableSet.inter (measurableSet_halfSpace i))
      intro x hx
      exact congrArg (fun a ↦ a (frame n)) (pullback_d A σ η hU hσ hη hx.1).symm
    _= -(∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},faceCoefficient n i (pullback σ η (i.insertNth 0 y))) :=
      local_halfSpace_stokes i (pullback σ η) hU hK hKU (pullback_smooth A σ η hU hσ hη) hs
    _= -(∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},
        ((-1 : ℤ)^i.val) • pullback (σ ∘ i.insertNth (α := fun _ ↦ ℝ) 0) η y (fun j ↦ Pi.single j 1)) := by
      congr 1
      apply setIntegral_congr_fun hV
      exact fun y hy ↦ local_boundary_pullback_coefficient σ η hU hσ i y hy
    _=_ := by
      simp only [zsmul_eq_mul,integral_const_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
        pow_succ,mul_neg_one,neg_mul]

end ANNS.ManifoldExteriorDerivative
