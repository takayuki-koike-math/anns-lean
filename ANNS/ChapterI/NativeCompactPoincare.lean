module

public import ANNS.ChapterI.NativeDualDimension
public import ANNS.ChapterI.NativeCompactPoincareBasic

/-! # Compact Poincare duality for actual nontrivial flat coefficients

The map is the already constructed intrinsic integral, followed by evaluation
of compact currents on dual-coefficient de Rham classes. Finite-dimensionality
is proved from a finite topological good cover or a supplied triangulation.
No duality or de Rham comparison is included among the inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

def compactPoincareEquivGoodCover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → t.inf U=⊥ ∨ ContractibleSpace (t.inf U : Opens M))
    (hcover : s.sup U=⊤) (p q : ℕ) (h : p+q=n) :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ] Module.Dual ℂ (c.nativeDeRham hc A q) := by
  let := c.nativeDeRham_finite_topological_good_cover hc A s U hgood hcover q
  let := c.nativeDeRham_finite_topological_good_cover hc A s U hgood hcover (q+1)
  exact compactPoincareEquivOfFinite c hc A O K p q h

def compactPoincareEquivTriangulation {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (p q : ℕ) (h : p+q=n) :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ] Module.Dual ℂ (c.nativeDeRham hc A q) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  let := c.nativeDeRham_finite_triangulation hc A T (q+1)
  exact compactPoincareEquivOfFinite c hc A O K p q h

include O K in
theorem compactPoincare_finrank {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (FlatPrimalDeRham.Cohomology c hc A p)=
      Module.finrank ℂ (c.nativeDeRham hc A q) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  rw [(compactPoincareEquivTriangulation c hc A O K T p q h).finrank_eq]
  exact Subspace.dual_finrank_eq

end ANNS.NativeFixedIntegration
