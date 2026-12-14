module

public import ANNS.ChapterI.GreeneLineReal
public import ANNS.ChapterI.GreeneLineGeometry
public import ANNS.ChapterI.HodgeEnergy

/-! # Pointwise energy of functions and differentials in the unit line geometry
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
open ManifoldZeroCohomology
variable {F G : M → ℂ}

theorem zero_pair (u v : BundleConnection.Forms A 0) (x : M) :
    (A.formCover (Fin 0)).pointPair ((geometry A).metric 0) u v x =
      value A v x * conj (value A u x) := by
  rw [pointPair,geometry_formula,coefficientPair,rawPair,Fintype.sum_unique]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_mul]
  change scalarForm A v x _ * conj (scalarForm A u x _) = _
  have h (w : BundleConnection.Forms A 0) (t : Fin 0 → TangentSpace 𝓘(ℝ,Chart n) x) :
      scalarForm A w x t = value A w x := congrArg _ (Subsingleton.elim _ _)
  rw [h,h]

theorem paired_derivatives (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ g) (x : M) :
    let D := Hodge.derivative A (connection A) 0
    (A.formCover (Fin 1)).pointPair ((geometry A).metric 1)
      (D.map (realForm A hf)) (D.map (realForm A hg)) x = (Beltrami.energy n f g x : ℂ) := by
  dsimp only
  rw [pointPair,geometry_formula,coefficientPair,rawPair]
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  let b := basisAt n x
  let t (h : M → ℝ) : TangentSpace 𝓘(ℝ,Chart n) x →L[ℝ] ℝ := mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) h x
  have he : Beltrami.energy n f g x = ∑ i,t f (b i) * t g (b i) :=
    (dual_sum b (t f) (t g)).symm
  rw [he,Complex.ofReal_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun s ↦ ?_
  let D := Hodge.derivative A (connection A) 0
  change scalarForm A (D.map (realForm A hg)) x (b.toBasis ∘ s) *
    conj (scalarForm A (D.map (realForm A hf)) x (b.toBasis ∘ s)) =
      ((t f (b (s 0)) * t g (b (s 0)) : ℝ) : ℂ)
  unfold D
  rw [d_real,d_real,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
  rfl


end FlatLine

end ANNS.GreeneWu
