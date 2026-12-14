module

public import ANNS.ChapterI.NativeFiniteDiffeomorphicCover
public import ANNS.ChapterI.NativeFiniteCoverDimension
public import ANNS.ChapterI.NativeCompactIntegration

/-! # Finite dimensions and compact-base comparison on smooth cube covers

The cover geometry supplies the local calculations. Mayer-Vietoris gives
finite dimensionality, while the actual integration equivalence gives the
dimension equality and, on a compact base, the compact-current comparison.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

omit [T2Space M] [SigmaCompactSpace M] in
theorem finiteOn_diffeomorphic_cube (W : Opens M) (hW : HasDiffeomorphicCubeChart c hc A W) :
    FiniteOn c hc A W := by
  obtain ⟨j,hj,e,he,hi,hs,ht⟩ := hW
  intro p
  cases p with
  | zero =>
    exact FiniteDimensional.of_injective
      (NativeOpenFlat.diffeomorphicCubeZeroEquiv c hc A W j hj e he hi hs ht).toLinearMap
      (NativeOpenFlat.diffeomorphicCubeZeroEquiv c hc A W j hj e he hi hs ht).injective
  | succ p =>
    let : Subsingleton (NativeOpenFlat.Cohomology c hc A W (p+1)) :=
      NativeOpenFlat.diffeomorphicCube_positive c hc A W j hj e he hi hs ht p
    infer_instance

variable {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasDiffeomorphicCubeChart c hc A (t.inf U))

include hgood in
theorem finiteOn_finite_diffeomorphic_cover : FiniteOn c hc A (s.sup U) := by
  apply finiteOn_finset c hc A s U
  intro t ht hs
  rcases hgood t ht hs with he | he
  · rw [he]
    exact finiteOn_bot c hc A
  · exact finiteOn_diffeomorphic_cube c hc A (t.inf U) he

include O K hgood in
theorem current_finite_diffeomorphic_cover (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) (s.sup U) q) :=
  current_finite_of_comparison c hc A O K (s.sup U)
    (finiteOn_finite_diffeomorphic_cover c hc A s U hgood)
    (comparisonOn_finite_diffeomorphic_cover c hc A O K s U hgood) p q h

include O K hgood in
theorem finite_diffeomorphic_finrank_eq (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (NativeOpenFlat.Cohomology c hc A (s.sup U) p)=
      Module.finrank ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) (s.sup U) q) :=
  (finiteDiffeomorphicIntegrationEquiv c hc A O K s U hgood p q h).finrank_eq

include hgood in
theorem global_finite_diffeomorphic_cover (hcover : s.sup U=⊤) (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  have hfinite := finiteOn_finite_diffeomorphic_cover c hc A s U hgood
  rw [hcover] at hfinite
  let := hfinite p
  exact FiniteDimensional.of_surjective (NativeOpenFlat.topCohomologyEquiv c hc A p).toLinearMap
    (NativeOpenFlat.topCohomologyEquiv c hc A p).surjective

variable [CompactSpace M]

def compactFiniteDiffeomorphicIntegrationEquiv (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n p :=
  (globalFiniteDiffeomorphicIntegrationEquiv c hc A O K s U hgood hcover p q h).trans
    ((FlatBundleCurrents.compactBaseCohomologyEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q).symm.trans
        (ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)).symm)

theorem compactFiniteDiffeomorphicIntegrationEquiv_apply (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) (a : FlatPrimalDeRham.Cohomology c hc A p) :
    compactFiniteDiffeomorphicIntegrationEquiv c hc A O K s U hgood hcover p q h a=
      compactGeometricCohomologyMap c hc A O K p q h a := rfl

include O K hgood in
theorem compact_current_finite_diffeomorphic_cover (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n p) := by
  let := global_finite_diffeomorphic_cover c hc A s U hgood hcover p
  exact FiniteDimensional.of_surjective
    (compactFiniteDiffeomorphicIntegrationEquiv c hc A O K s U hgood hcover p q h).toLinearMap
    (compactFiniteDiffeomorphicIntegrationEquiv c hc A O K s U hgood hcover p q h).surjective

end ANNS.NativeFixedIntegration
