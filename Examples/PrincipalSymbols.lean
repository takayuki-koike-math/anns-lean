import ANNS

/-! Consumer examples for I.8.26: actual covectors, fiber maps, smoothness and cover changes. -/
noncomputable section
open ANNS Bundle
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C D : SmoothBundle.CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {m : ℕ} (P : C.DifferentialOperator m)

example (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ) : B x →ₗ[ℂ] B x :=
  C.realPrincipalSymbol P x ξ

example (j k : C.Index) (x : M) (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    C.coordinateSymbol P j x ξ=C.coordinateSymbol P k x ξ :=
  C.coordinateSymbol_independent P j k hj hk ξ

example : ContMDiff
    (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.RealModel (E := Fin n → ℝ)))
    (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,(Fin r → ℂ) →L[ℂ] (Fin r → ℂ))) ∞ (C.realPrincipalBundleMap P) :=
  C.realPrincipalBundleMap_contMDiff P

example (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ) (t : ℝ) :
    C.realPrincipalSymbol P x (t • ξ)=(t : ℂ)^m • C.realPrincipalSymbol P x ξ :=
  C.realPrincipalSymbol_homogeneous P x ξ t

example (Q : D.DifferentialOperator m)
    (hPQ : ∀ s,C.changeCover D (P.map s)=Q.map (C.changeCover D s))
    (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    C.principalSymbol P x ξ=D.principalSymbol Q x ξ :=
  C.principalSymbol_cover_independent D P Q hPQ x ξ

example (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    ∃ f : M → ℂ,ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f ∧ HasCompactSupport f ∧
      f x=0 ∧ mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x=ξ :=
  ManifoldSmoothGerms.exists_prescribed_differential x ξ

example (x : M) (v : B x) : ∃ s : C.compactSections,C.glue s.val x=v :=
  C.exists_compact_section_value x v
