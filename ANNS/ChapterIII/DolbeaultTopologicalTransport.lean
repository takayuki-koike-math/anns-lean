module

public import ANNS.ChapterIII.DolbeaultTransport
public import ANNS.ChapterIII.DolbeaultContinuousMap

/-! # ANNS III.2.115. Isomorphisms of topological complexes induce homeomorphisms of unreduced quotients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology


variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)

variable {G : ℕ → Type} [∀ n,AddCommGroup (G n)] [∀ n,Module ℂ (G n)]
    [∀ n,TopologicalSpace (G n)]
    (E : ∀ n,G n →L[ℂ] G (n+1)) (k : ∀ n,(E (n+1)).comp (E n) = 0)

    (e : ∀ j,F j ≃L[ℂ] G j) (he : ∀ j x, e (j+1) (D j x) = E j (e j x))

def transportCL (j : ℕ) : Group D h j ≃L[ℂ] Group E k j where
  toLinearEquiv := transport (delta D) (square D h) (delta E) (square E k)
    (fun i ↦ (e i).toLinearEquiv) he j
  continuous_toFun := (mapCL D h E k (fun i ↦ (e i).toContinuousLinearMap) he j).continuous
  continuous_invFun := (mapCL E k D h (fun i ↦ (e i).symm.toContinuousLinearMap)
    (inverse_commutes (delta D) (delta E) (fun i ↦ (e i).toLinearEquiv) he) j).continuous

end ANNS.ChapterIII.DolbeaultQuotient
