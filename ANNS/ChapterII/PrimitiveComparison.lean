module

public import ANNS.ChapterI.NativeCechZigzag
public import ANNS.ChapterI.NativeOpenParallelCohomology

/-! # ANNS II.3.84. The signed comparison on an arbitrary good cover

I.8.43 on the open intersections removes chart-subordination from I.8.54.
We work on the union of the opens, which is the whole manifold for a cover.
The sign is the one in A.1.5, namely δf = −z and Df = ω.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Primitive
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)
    (hU : ∀ q (t : Fin (q+1) → κ), (intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

include hU in
theorem primitives (p q : ℕ) (a : Cochain A U (p+1) q)
    (ha : differential A (c.nativePrimalConnection hc A) U (p+1) q a = 0) :
    ∃ b : Cochain A U p q, differential A (c.nativePrimalConnection hc A) U p q b = a := by
  have H (t : Fin (q+1) → κ) : ∃ b : Open.Space A (intersection U t) p,
      NativeOpenFlat.d c hc A (intersection U t) p b = a t := by
    by_cases ht : (intersection U t : Set M).Nonempty
    · let := hU q t ht
      exact NativeOpenFlat.contractible_primitive c hc A (intersection U t) p (a t) (congrFun ha t)
    · exact ⟨0,(map_zero _).trans (empty_component A U (p+1) q a t ht).symm⟩
  choose b hb using H
  exact ⟨b,funext hb⟩

include hU in
theorem columns : (signedDiagram c hc A U).ColumnsExact := by
  intro q p a ha
  change (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U (p+1) q a = 0 at ha
  obtain ⟨b,hb⟩ := primitives c hc A U hU p q a ((smul_eq_zero.mp ha).resolve_left (by simp))
  refine ⟨(-1 : ℂ)^q • b,?_⟩
  change (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U p q ((-1 : ℂ)^q • b) = a
  rw [map_smul,hb,smul_smul,← mul_pow]
  simp

def parallelTotal (n : ℕ) : ParallelCohomology c hc A U n ≃ₗ[ℂ]
    (signedDiagram c hc A U).total.Cohomology (signedDiagram c hc A U).d_square n :=
  (parallelGradedCohomologyEquiv c hc A U n).trans
    ((signedDiagram c hc A U).edgeComparisonEquiv (columns c hc A U hU) n)

def comparison (n : ℕ) : NativeOpenFlat.Cohomology c hc A (ambient U) n ≃ₗ[ℂ]
    ParallelCohomology c hc A U n :=
  (globalGeneralTotalEquiv c hc A U n).trans (parallelTotal c hc A U hU n).symm

theorem comparison_on_charts (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (n : ℕ) : comparison c hc A U hU n = deRhamCechEquiv c hc A U j hj hU n := rfl

abbrev Form := NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A (ambient U)) 1
abbrev Cycle := NonnegativeCohomology.cycles (parallelCoboundary c hc A U) 1
abbrev formClass := NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A (ambient U)) 1

omit [T2Space M] [SigmaCompactSpace M] in
/-- The literal signed total coboundary of the zero-cochain f is ω − z. -/
theorem total_formula (a : Form c hc A U) (f : Cochain A U 0 0)
    (hf : differential A (c.nativePrimalConnection hc A) U 0 0 f = augmentation A U 1 a.val)
    (z : Cycle c hc A U) (hz : z.val.val = -coboundary A U 0 0 f) :
    (signedDiagram c hc A U).d (FirstQuadrant.single (fun p q ↦ Cochain A U q p) 0 0 f) =
      (globalTotalCycle c hc A U 1 a).val - (parallelTotalCycle c hc A U 1 z).val := by
  let C := fun p q ↦ Cochain A U q p
  rw [(signedDiagram c hc A U).d_single]
  change FirstQuadrant.single C 1 0 (coboundary A U 0 0 f) +
      FirstQuadrant.single C 0 1 ((-1 : ℂ)^0 • differential A (c.nativePrimalConnection hc A) U 0 0 f) =
    FirstQuadrant.single C 0 1 (augmentation A U 1 a.val) - FirstQuadrant.single C 1 0 z.val.val
  rw [pow_zero,one_smul,hf,hz,FirstQuadrant.single_neg,sub_neg_eq_add,add_comm]

theorem comparison_primitives (a : Form c hc A U) (f : Cochain A U 0 0)
    (hf : differential A (c.nativePrimalConnection hc A) U 0 0 f = augmentation A U 1 a.val)
    (z : Cycle c hc A U) (hz : z.val.val = -coboundary A U 0 0 f) :
    comparison c hc A U hU 1 (formClass c hc A U a) = parallelClassOf c hc A U 1 z := by
  apply (parallelTotal c hc A U hU 1).injective
  rw [comparison,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,formClass,
    globalGeneralTotal_classOf]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk (parallelTotalCycle c hc A U 1 z)
  apply (Submodule.Quotient.eq _).mpr
  let C := fun p q ↦ Cochain A U q p
  exact ⟨⟨FirstQuadrant.single C 0 0 f, FirstQuadrant.single_diagonal C 0 0 f⟩,
    Subtype.ext (total_formula c hc A U a f hf z hz)⟩

end ANNS.ChapterII.Primitive
