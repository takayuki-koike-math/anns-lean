module

import ANNS.ChapterI.NativeCompactPoincareSupport

/-! Reuse the actual nontrivial flat-bundle integral pairing.

A triangulation is explicit geometric data. Finiteness, Hausdorffness,
closed-range duality and the form/current comparison are library conclusions.
No trivialization of the ambient bundle is supplied.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle ANNS
open scoped ContDiff Manifold

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (T : SimplicialStars.Triangulation M κ)

include T in
example (q : ℕ) : FiniteDimensional ℂ (c.nativeDeRham hc A q) :=
  c.nativeDeRham_finite_triangulation hc A T q

include T in
example (q : ℕ) : T2Space (c.nativeDeRham hc A q) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  exact c.nativeDeRham_t2_of_finite hc A q

include T in
example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) :
    Nonempty (FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      Module.Dual ℂ (c.nativeCompactSupportDeRham hc A q)) :=
  ⟨NativeFixedIntegration.compactSupportPoincareEquivTriangulation c hc A O K T p q h⟩

include T in
example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (FlatPrimalDeRham.Cohomology c hc A p)=
      Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q) :=
  NativeFixedIntegration.compactSupportPoincare_finrank c hc A O K T p q h
