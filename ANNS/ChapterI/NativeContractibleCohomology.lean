module

public import ANNS.ChapterI.FlatContractibleNativeForms
public import ANNS.ChapterI.FlatPrimalScalarZero
public import ANNS.ChapterI.ManifoldZeroCohomology

/-! # I.8.43 in every degree for the original nontrivial flat bundle

Topological contractibility suffices. The auxiliary scalar atlas and the
flat frame are constructed. Degree zero is evaluation in that actual
parallel frame; positive closed native forms have native primitives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.NativeContractible
open BundleConnection FlatPrimalDeRham

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ContractibleSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def scalarCenters : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)) :=
  (SmoothBundle.nonempty_adaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))).some

theorem primitive (p : ℕ) (α : Primal.Forms A (p+1)) (hα : d c hc A (p+1) α=0) :
    ∃ β : Primal.Forms A p,d c hc A p β=α :=
  contractible_primitive c hc A (scalarCenters (E := E) (M := M)) p α hα

theorem positive_subsingleton (p : ℕ) : Subsingleton (Cohomology c hc A (p+1)) :=
  contractible_positive_subsingleton c hc A (scalarCenters (E := E) (M := M)) p

def zeroEquiv (a : M) : Cohomology c hc A 0 ≃ₗ[ℂ] (Fin r → ℂ) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  exact (FlatPrimalDeRham.zeroEquiv c hc A).trans
    ((c.scalarZeroCyclesEquiv hc A (scalarCenters (E := E) (M := M))).trans
      (LinearEquiv.piCongrRight (fun _ : Fin r ↦
        ManifoldZeroCohomology.cyclesEquiv (scalarCenters (E := E) (M := M)) a)))

omit [T2Space M] in
theorem zeroEquiv_classOf (a : M) (α : cycles c hc A 0) :
    let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
    zeroEquiv c hc A a (classOf c hc A 0 α)=
      c.nativeFlatEquiv hc a (α.val.val a (fun i : Fin 0 ↦ i.elim0)) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  funext i
  exact c.toScalarComponents_apply hc A (scalarCenters (E := E) (M := M)) α.val i a (fun j : Fin 0 ↦ j.elim0)

def singularEquiv (a : M) : (p : ℕ) → Cohomology c hc A p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M (Fin r → ℂ) p
  | 0 => (zeroEquiv c hc A a).trans (AlgebraicTopology.singularCohomologyZeroComplexEquiv M (Fin r → ℂ)).symm
  | p+1 => by
      let : Subsingleton (Cohomology c hc A (p+1)) := positive_subsingleton c hc A p
      let : Subsingleton (AlgebraicTopology.SingularCohomology M (Fin r → ℂ) (p+1)) :=
        AlgebraicTopology.singularCohomology_positive_of_contractible M (Fin r → ℂ) (p+1) (Nat.succ_ne_zero p)
      exact LinearEquiv.ofSubsingleton _ _

end ANNS.NativeContractible
