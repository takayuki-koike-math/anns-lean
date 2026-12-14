module

public import ANNS.ChapterI.SmoothSingularDeRhamComparison
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # Representatives, exactness, and contractible-manifold primitives

These consequences use the proved actual period isomorphism. In
particular topological contractibility is sufficient; no smooth
contraction or global chart is supplied for scalar Poincare exactness.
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

namespace ANNS.ManifoldDeRham

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem classOf_zero_iff_exact (p : ℕ) (α : cycles A (p+1)) :
    classOf A (p+1) α=0 ↔ ∃ β : Space A p,d A p β=α.val := by
  constructor
  · intro h
    obtain ⟨β,hβ⟩ := (show α ∈ (boundary A p).range from (Submodule.Quotient.mk_eq_zero _).mp h)
    exact ⟨β,congrArg Subtype.val hβ⟩
  · rintro ⟨β,hβ⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β,Subtype.ext hβ⟩

variable [T2Space M] [SigmaCompactSpace M]

theorem ordinaryPeriod_zero_iff_exact (p : ℕ) (α : cycles A (p+1)) :
    SmoothSingular.ordinaryPeriodCohomology A (p+1) (classOf A (p+1) α)=0 ↔
      ∃ β : Space A p,d A p β=α.val := by
  rw [← classOf_zero_iff_exact A p α]
  constructor
  · intro h
    apply (SmoothSingular.ordinaryPeriodCohomology_bijective A (p+1)).1
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

theorem ordinary_closed_representative (q : ℕ) (y : AlgebraicTopology.SingularCohomology M ℂ q) :
    ∃ α : cycles A q,SmoothSingular.ordinaryPeriodCohomology A q (classOf A q α)=y := by
  obtain ⟨x,hx⟩ := (SmoothSingular.ordinaryPeriodCohomology_bijective A q).2 y
  obtain ⟨α,hα⟩ := classOf_surjective A q x
  exact ⟨α,by rw [hα]; exact hx⟩

variable [ContractibleSpace M]

theorem contractible_positive_subsingleton (p : ℕ) : Subsingleton (Cohomology A (p+1)) := by
  let : Subsingleton (AlgebraicTopology.SingularCohomology M ℂ (p+1)) :=
    AlgebraicTopology.singularCohomology_positive_of_contractible M ℂ (p+1) (Nat.succ_ne_zero p)
  exact (SmoothSingular.deRhamOrdinaryPeriodEquiv A (p+1)).injective.subsingleton

theorem contractible_primitive (p : ℕ) (α : Space A (p+1)) (hα : d A (p+1) α=0) :
    ∃ β : Space A p,d A p β=α := by
  let : Subsingleton (Cohomology A (p+1)) := contractible_positive_subsingleton A p
  exact (classOf_zero_iff_exact A p ⟨α,hα⟩).mp (Subsingleton.elim _ _)

def contractibleZeroEquiv : Cohomology A 0 ≃ₗ[ℂ] ℂ :=
  (SmoothSingular.deRhamOrdinaryPeriodEquiv A 0).trans
    (AlgebraicTopology.singularCohomologyZeroComplexEquiv M ℂ)

end ANNS.ManifoldDeRham
