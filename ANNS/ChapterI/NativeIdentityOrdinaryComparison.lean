module

public import ANNS.ChapterI.NativeIdentityCechComparison
public import ANNS.ChapterI.SmallSingularSubdivisionComparison

/-! # General-manifold de Rham comparison from geometric cover/subdivision data

The ordinary singular target is mathlib's actual integer-chain dual
quotient. The only remaining construction data is geometric: a supplied
chart-subordinate good cover and actual support-controlled subdivision.
No final cohomology equivalence or universal-coefficient premise is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeIdentityFlat
open NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    {κ : Type*} (U : κ → Opens M)
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t))
    (hcover : ambient U=⊤)
    (D : SubcomplexSubdivision.Data (SmallSingular.cover M (fun i ↦ (U i : Set M))))

def globalDeRhamOrdinaryEquiv (q : ℕ) : FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M (Fin r → ℂ) q :=
  (globalDeRhamSmallSingularEquiv c hc A ht U j hj hU hcover q).trans
    (SmallSingular.ordinaryRestrictionEquiv M (fun i ↦ (U i : Set M)) (Fin r → ℂ) D q).symm

theorem globalDeRhamOrdinaryEquiv_restriction (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    SmallSingular.ordinaryRestriction M (fun i ↦ (U i : Set M)) (Fin r → ℂ) q
        (globalDeRhamOrdinaryEquiv c hc A ht U j hj hU hcover D q x)=
      globalDeRhamSmallSingularEquiv c hc A ht U j hj hU hcover q x :=
  (SmallSingular.ordinaryRestrictionEquiv M (fun i ↦ (U i : Set M)) (Fin r → ℂ) D q).apply_symm_apply _

end ANNS.NativeIdentityFlat
