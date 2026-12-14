module

public import ANNS.ChapterI.NativeIdentityOrdinaryComparison
public import ANNS.ChapterI.SmallSingularOpenCover

/-! # General-manifold ordinary comparison without subdivision inputs

A chart-subordinate good open cover suffices. The actual ordinary-singular
comparison now uses the constructed subdivision and homotopy. In rank one
the coefficient target is literally complex numbers.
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

theorem openCover_mem {M κ : Type*} [TopologicalSpace M] (U : κ → Opens M)
    (hcover : ambient U=⊤) (x : M) : ∃ i,x ∈ U i := by
  have hx : x ∈ ambient U := by rw [hcover]; trivial
  simpa [ambient] using hx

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

def globalDeRhamOpenCoverOrdinaryEquiv (q : ℕ) : FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M (Fin r → ℂ) q :=
  globalDeRhamOrdinaryEquiv c hc A ht U j hj hU hcover
    (SingularSubdivision.data M (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen)
      (openCover_mem U hcover)) q

theorem globalDeRhamOpenCoverOrdinaryEquiv_restriction (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    SmallSingular.ordinaryRestriction M (fun i ↦ (U i : Set M)) (Fin r → ℂ) q
        (globalDeRhamOpenCoverOrdinaryEquiv c hc A ht U j hj hU hcover q x)=
      globalDeRhamSmallSingularEquiv c hc A ht U j hj hU hcover q x :=
  globalDeRhamOrdinaryEquiv_restriction c hc A ht U j hj hU hcover _ q x

end ANNS.NativeIdentityFlat

namespace ANNS.NativeIdentityFlat
open NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    {κ : Type*} (U : κ → Opens M)
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t))
    (hcover : ambient U=⊤)

def globalDeRhamOrdinaryScalarEquiv (q : ℕ) : FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ q :=
  (globalDeRhamSmallSingularScalarEquiv c hc A ht U j hj hU hcover q).trans
    (SmallSingular.ordinaryOpenCoverEquiv M (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen)
      (openCover_mem U hcover) ℂ q).symm

theorem globalDeRhamOrdinaryScalarEquiv_restriction (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    SmallSingular.ordinaryRestriction M (fun i ↦ (U i : Set M)) ℂ q
        (globalDeRhamOrdinaryScalarEquiv c hc A ht U j hj hU hcover q x)=
      globalDeRhamSmallSingularScalarEquiv c hc A ht U j hj hU hcover q x :=
  (SmallSingular.ordinaryOpenCoverEquiv M (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen)
    (openCover_mem U hcover) ℂ q).apply_symm_apply _

end ANNS.NativeIdentityFlat
