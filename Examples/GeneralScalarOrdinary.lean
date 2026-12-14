module

import ANNS.ChapterI.NativeIdentityScalarOrdinaryComparison

/-! The original scalar forms on an arbitrary manifold; the covers may differ. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set TopologicalSpace Bundle
open scoped ContDiff Manifold
open ANNS ANNS.NativeCechForms ANNS.NativeIdentityFlat

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ] ManifoldDeRham.Cohomology D p :=
  scalarCohomologyEquiv c hc A ht D p

example (p : ℕ) (η : BundleConnection.Primal.Forms A p) :
    scalarFormsEquiv c hc A ht D (p+1) (FlatPrimalDeRham.d c hc A p η)=
      ManifoldDeRham.d D p (scalarFormsEquiv c hc A ht D p η) :=
  scalarFormsEquiv_d c hc A ht D p η

-- The supplied hypothesis is geometric: a chart-subordinate good open cover.
-- Subdivision and all comparison theorems are constructed in the library.
example {κ : Type*} (U : κ → Opens M) (j : κ → A.Index)
    (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t))
    (hcover : ambient U=⊤) (q : ℕ) :
    ManifoldDeRham.Cohomology D q ≃ₗ[ℂ] AlgebraicTopology.SingularCohomology M ℂ q :=
  originalScalarOrdinaryEquiv c hc A ht D U j hj hU hcover q
