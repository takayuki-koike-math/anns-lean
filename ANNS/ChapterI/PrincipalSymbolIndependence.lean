module

public import ANNS.ChapterI.BundleDifferentialOperator
public import ANNS.ChapterI.ManifoldPrescribedDifferential
public import ANNS.ChapterI.BundlePrescribedValue

/-! # Intrinsic principal symbols: the coordinate-independence assertion of I.8.26

Every covector and every fiber value are realized by proved compact smooth
test data. Applying the global operator to their exponential products gives
the same fiber-valued polynomial in every chart. Coefficient comparison
proves independence, rather than placing it in the operator data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {m : ℕ} (P : C.DifferentialOperator m)

theorem coordinateSymbol_on_differential (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (s : C.compatible)
    (j k : C.Index) {x : M} (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source)
    (hfx : f x=0) :
    C.coordinateSymbol P j x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x) (C.glue s x)=
      C.coordinateSymbol P k x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x) (C.glue s x) := by
  let L := ((C.trivialization k).linearMapAt ℂ x).comp ((C.trivialization j).symmₗ ℂ x)
  have he (t : ℂ) : L (fun a ↦ (C.symbolPolynomial P f s j x a).eval t)=
      fun a ↦ (C.symbolPolynomial P f s k x a).eval t := by
    change (C.trivialization k).linearMapAt ℂ x
      ((C.trivialization j).symmₗ ℂ x (fun a ↦ (C.symbolPolynomial P f s j x a).eval t))=_
    rw [C.symbolPolynomial_eval P f hf s j hj hfx t,
      ← C.symbolPolynomial_eval P f hf s k hk hfx t]
    exact (C.trivialization k).linearMapAt_symmₗ (C.source_subset k hk) _
  have H := PolynomialCoefficients.linear_naturality L _ _ he m
  have H' := congrArg ((C.trivialization k).symmₗ ℂ x) H
  change (C.trivialization k).symmₗ ℂ x
    ((C.trivialization k).linearMapAt ℂ x ((C.trivialization j).symmₗ ℂ x _))=_ at H'
  rw [(C.trivialization k).symmₗ_linearMapAt (C.source_subset k hk),
    C.symbolPolynomial_top P f hf s j hj,C.symbolPolynomial_top P f hf s k hk] at H'
  exact H'

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

theorem coordinateSymbol_independent (j k : C.Index) {x : M}
    (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    C.coordinateSymbol P j x ξ=C.coordinateSymbol P k x ξ := by
  obtain ⟨f,hf,_,hfx,hdf⟩ := ManifoldSmoothGerms.exists_prescribed_differential x ξ
  apply LinearMap.ext
  intro v
  obtain ⟨s,hs⟩ := C.evaluation_surjective x v
  change C.glue s x=v at hs
  have H := C.coordinateSymbol_on_differential P f hf s j k hj hk hfx
  rwa [hdf,hs] at H

def principalSymbol (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) : B x →ₗ[ℂ] B x :=
  C.coordinateSymbol P (C.covers x).choose x ξ

theorem principalSymbol_eq (j : C.Index) {x : M} (hx : x ∈ (C.chart j).source)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    C.principalSymbol P x ξ=C.coordinateSymbol P j x ξ :=
  C.coordinateSymbol_independent P _ j (C.covers x).choose_spec hx ξ

omit [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem principalSymbol_homogeneous (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) (t : ℂ) :
    C.principalSymbol P x (t • ξ)=t^m • C.principalSymbol P x ξ := by
  apply LinearMap.ext
  intro v
  unfold principalSymbol coordinateSymbol
  simp only [LinearMap.comp_apply,LinearMap.smul_apply]
  have he (j : C.Index) : C.covectorCoordinates j x (t • ξ)=t • C.covectorCoordinates j x ξ := rfl
  rw [he,CoordinatePDE.symbol_homogeneous,map_smul]

def realPrincipalSymbol (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ) : B x →ₗ[ℂ] B x :=
  C.principalSymbol P x (Complex.ofRealCLM.comp ξ)

end ANNS.SmoothBundle.CoordinateCover
