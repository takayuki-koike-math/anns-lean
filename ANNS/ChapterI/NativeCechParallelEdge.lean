module

public import ANNS.ChapterI.NativeCechGlobalComparison

/-! # The native local-system Cech edge

The coefficients are actual parallel zero-forms on the intersections,
namely sections annihilated by the constructed flat connection. Their Cech
differential is the restriction coboundary. This avoids choosing unrelated
constant frames on different intersections of a nontrivial flat bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeCechFlat
open BundleConnection.Primal NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)

def parallelCochains (q : ℕ) : Submodule ℂ (Cochain A U 0 q) :=
  (differential A (c.nativePrimalConnection hc A) U 0 q).ker

instance (q : ℕ) : AddCommGroup (parallelCochains c hc A U q) := (parallelCochains c hc A U q).addCommGroup
instance (q : ℕ) : Module ℂ (parallelCochains c hc A U q) := (parallelCochains c hc A U q).module

def parallelCoboundary (q : ℕ) : parallelCochains c hc A U q →ₗ[ℂ] parallelCochains c hc A U (q+1) :=
  ((coboundary A U 0 q).comp (parallelCochains c hc A U q).subtype).codRestrict _ (fun a ↦ by
    change differential A (c.nativePrimalConnection hc A) U 0 (q+1) (coboundary A U 0 q a.val)=0
    rw [differential_coboundary,a.property,map_zero])

theorem parallelCoboundary_square (q : ℕ) (a : parallelCochains c hc A U q) :
    parallelCoboundary c hc A U (q+1) (parallelCoboundary c hc A U q a)=0 :=
  Subtype.ext (LinearMap.congr_fun (coboundary_square A U 0 q) a.val)

abbrev ParallelCohomology (q : ℕ) := NonnegativeCohomology.Cohomology
  (parallelCoboundary c hc A U) (parallelCoboundary_square c hc A U) q

def signedParallelEquiv (q : ℕ) : parallelCochains c hc A U q ≃ₗ[ℂ]
    ((signedDiagram c hc A U).vertical q 0).ker where
  toFun a := ⟨a.val,by
    change (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U 0 q a.val=0
    rw [a.property,smul_zero]⟩
  invFun a := ⟨a.val,by
    have H : (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U 0 q a.val=0 := a.property
    exact (smul_eq_zero.mp H).resolve_left (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def parallelGradedEquiv (q : ℕ) : parallelCochains c hc A U q ≃ₗ[ℂ]
    (signedDiagram c hc A U).edge.space q :=
  (signedParallelEquiv c hc A U q).trans ((signedDiagram c hc A U).edgeSpaceEquiv q).symm

theorem parallelGradedEquiv_apply (q : ℕ) (a : parallelCochains c hc A U q) :
    (parallelGradedEquiv c hc A U q a).val=
      FirstQuadrant.single (fun p q ↦ Cochain A U q p) q 0 a.val := rfl

theorem parallelGradedEquiv_d (q : ℕ) (a : parallelCochains c hc A U q) :
    (signedDiagram c hc A U).d (parallelGradedEquiv c hc A U q a).val=
      (parallelGradedEquiv c hc A U (q+1) (parallelCoboundary c hc A U q a)).val := by
  exact (signedDiagram c hc A U).d_edgeSingle q (signedParallelEquiv c hc A U q a)

def parallelGradedCohomologyEquiv (q : ℕ) : ParallelCohomology c hc A U q ≃ₗ[ℂ]
    (signedDiagram c hc A U).edge.Cohomology (signedDiagram c hc A U).d_square q :=
  NonnegativeCohomology.gradedCohomologyEquiv (parallelCoboundary c hc A U)
    (parallelCoboundary_square c hc A U) (signedDiagram c hc A U).edge
    (signedDiagram c hc A U).d_square (parallelGradedEquiv c hc A U) (parallelGradedEquiv_d c hc A U)
    ((signedDiagram c hc A U).edge_negative (-1) (by norm_num)) q

end ANNS.NativeCechFlat
