module

public import ANNS.ChapterI.PrincipalSymbolIndependence

/-! # Principal symbols are independent of the whole coordinate cover

The only comparison hypothesis says that two local differential descriptions
represent the same global operator on actual smooth sections. The resulting
fiber endomorphisms agree for every covector; no comparison of symbols is
assumed.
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
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C D : CoordinateCover (E := Fin n → ℝ) (r := r) B)

theorem changeCover_exponentialMultiply (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (t : ℂ) (s : C.compatible) :
    C.changeCover D (C.exponentialMultiply f hf t s)=
      D.exponentialMultiply f hf t (C.changeCover D s) := by
  apply D.glue_injective
  rw [C.changeCover_preserves_section D]
  funext x
  change C.glue (C.smoothMultiply _ _ s) x=D.glue (D.smoothMultiply _ _ (C.changeCover D s)) x
  rw [C.smoothMultiply_glue,D.smoothMultiply_glue,C.changeCover_preserves_section D]

variable {m : ℕ} (P : C.DifferentialOperator m) (Q : D.DifferentialOperator m)
    (hPQ : ∀ s,C.changeCover D (P.map s)=Q.map (C.changeCover D s))

include hPQ in
theorem coordinateSymbol_cover_on_differential (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (s : C.compatible)
    (j : C.Index) (k : D.Index) {x : M}
    (hj : x ∈ (C.chart j).source) (hk : x ∈ (D.chart k).source) (hfx : f x=0) :
    C.coordinateSymbol P j x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x) (C.glue s x)=
      D.coordinateSymbol Q k x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x) (C.glue s x) := by
  let L := ((D.trivialization k).linearMapAt ℂ x).comp ((C.trivialization j).symmₗ ℂ x)
  have he (t : ℂ) : L (fun a ↦ (C.symbolPolynomial P f s j x a).eval t)=
      fun a ↦ (D.symbolPolynomial Q f (C.changeCover D s) k x a).eval t := by
    have hop : C.glue (P.map (C.exponentialMultiply f hf t s))=
        D.glue (Q.map (D.exponentialMultiply f hf t (C.changeCover D s))) := by
      rw [← C.changeCover_exponentialMultiply D f hf t s,← hPQ,
        C.changeCover_preserves_section D]
    change (D.trivialization k).linearMapAt ℂ x
      ((C.trivialization j).symmₗ ℂ x (fun a ↦ (C.symbolPolynomial P f s j x a).eval t))=_
    rw [C.symbolPolynomial_eval P f hf s j hj hfx t,hop,
      ← D.symbolPolynomial_eval Q f hf (C.changeCover D s) k hk hfx t]
    exact (D.trivialization k).linearMapAt_symmₗ (D.source_subset k hk) _
  have H := PolynomialCoefficients.linear_naturality L _ _ he m
  have H' := congrArg ((D.trivialization k).symmₗ ℂ x) H
  change (D.trivialization k).symmₗ ℂ x
    ((D.trivialization k).linearMapAt ℂ x ((C.trivialization j).symmₗ ℂ x _))=_ at H'
  rw [(D.trivialization k).symmₗ_linearMapAt (D.source_subset k hk),
    C.symbolPolynomial_top P f hf s j hj,D.symbolPolynomial_top Q f hf (C.changeCover D s) k hk,
    C.changeCover_preserves_section D] at H'
  exact H'

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

include hPQ in
theorem principalSymbol_cover_independent (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    C.principalSymbol P x ξ=D.principalSymbol Q x ξ := by
  obtain ⟨f,hf,_,hfx,hdf⟩ := ManifoldSmoothGerms.exists_prescribed_differential x ξ
  apply LinearMap.ext
  intro v
  obtain ⟨s,hs⟩ := C.evaluation_surjective x v
  change C.glue s x=v at hs
  have H := C.coordinateSymbol_cover_on_differential D P Q hPQ f hf s
    (C.covers x).choose (D.covers x).choose (C.covers x).choose_spec (D.covers x).choose_spec hfx
  rw [hdf,hs] at H
  exact H

end ANNS.SmoothBundle.CoordinateCover
