module

public import ANNS.ChapterI.NativeCechFlatTotal
public import ANNS.ChapterI.NativeOpenChartPoincare

/-! # Exact native flat columns on a good cover subordinate to adapted charts

The only cover assumptions are geometric: each member lies in an adapted
chart and each nonempty finite intersection is topologically contractible.
Primitives of the actual bundle-valued forms are constructed using the
proved local Poincare theorem; exactness itself is not an input.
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
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

include hj hU in
theorem column_primitive (p q : ℕ) (a : Cochain A U (p+1) q)
    (ha : differential A (c.nativePrimalConnection hc A) U (p+1) q a=0) :
    ∃ b : Cochain A U p q,differential A (c.nativePrimalConnection hc A) U p q b=a := by
  have H : ∀ t : Fin (q+1) → κ,∃ b : Open.Space A (intersection U t) p,
      NativeOpenFlat.d c hc A (intersection U t) p b=a t := by
    intro t
    by_cases ht : (intersection U t : Set M).Nonempty
    · let := hU q t ht
      exact NativeOpenFlat.chart_contractible_primitive c hc A (intersection U t) (j (t 0))
        (fun _ hx ↦ hj (t 0) (hx 0)) p (a t) (congrFun ha t)
    · exact ⟨0,(map_zero _).trans (empty_component A U (p+1) q a t ht).symm⟩
  choose b hb using H
  exact ⟨b,funext hb⟩

include hj hU in
theorem column_exact (p q : ℕ) :
    (differential A (c.nativePrimalConnection hc A) U p q).range=
      (differential A (c.nativePrimalConnection hc A) U (p+1) q).ker := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact differential_square c hc A U p q b
  · exact column_primitive c hc A U j hj hU p q a

include hj hU in
theorem signedDiagram_columns : (signedDiagram c hc A U).ColumnsExact := by
  intro q p a ha
  change (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U (p+1) q a=0 at ha
  have hclosed : differential A (c.nativePrimalConnection hc A) U (p+1) q a=0 :=
    (smul_eq_zero.mp ha).resolve_left (by simp)
  obtain ⟨b,hb⟩ := column_primitive c hc A U j hj hU p q a hclosed
  refine ⟨(-1 : ℂ)^q • b,?_⟩
  change (-1 : ℂ)^q • differential A (c.nativePrimalConnection hc A) U p q ((-1 : ℂ)^q • b)=a
  rw [map_smul,hb,smul_smul,← mul_pow]
  simp

end ANNS.NativeCechFlat
