module

public import ANNS.ChapterI.NativeFiniteRestrictionUnion
public import ANNS.ChapterI.CompactNeighborhoodInduction
public import ANNS.ChapterI.NativeFiniteDiffeomorphicDimension
public import ANNS.ChapterI.NativeGeneralIntegration

/-! # Finite rank of restriction across a compact subset for every flat bundle

The argument uses only the local cube calculation and Mayer–Vietoris.
Intersections of chart domains need no regularity or contractibility. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open NativeOpenFlat NativeCechForms

omit [T2Space M] [SigmaCompactSpace M] in
theorem exists_finite_neighborhood (W : Opens M) (x : M) (hx : x ∈ W) :
    ∃ U : Opens M, x ∈ U ∧ U ≤ W ∧ FiniteOn c hc A U := by
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  let V := openChartCover c hc A W j
  have hxV : x ∈ V := ⟨hx,hj⟩
  have hcov : ambient (chartRectangleCover c hc A V j)=V :=
    chartRectangleCover_ambient c hc A V j (fun _ h ↦ h.2)
  rw [← hcov] at hxV
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hxV
  let t := fun _ : Fin 1 ↦ i
  let U := intersection (chartRectangleCover c hc A V j) t
  have hxU : x ∈ U := fun _ ↦ hi
  have hUV : U ≤ V := by
    rw [← hcov]
    exact fun _ h ↦ Opens.mem_iSup.mpr ⟨i,h 0⟩
  refine ⟨U,hxU,hUV.trans inf_le_left,?_⟩
  rcases chartRectangleCover_good c hc A V j 0 t with h|h
  · change U=⊥ at h
    rw [h]
    exact finiteOn_bot c hc A
  · exact finiteOn_diffeomorphic_cube c hc A _ h

theorem finiteRestriction_across_compact (p : ℕ) (U W : Opens M) (h : U ≤ W)
    (s : Set M) (hs : IsCompact s) (hu : (U : Set M) ⊆ s) (hw : s ⊆ W) :
    FiniteRestriction c hc A p U W h := by
  let := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  induction p using Nat.strong_induction_on generalizing U W s with
  | ind p ih =>
    let P : Opens M → Prop := fun V ↦ ∃ hV : V ≤ W, FiniteRestriction c hc A p V W hV
    have hempty : P ⊥ := by
      let := finiteOn_bot c hc A p
      exact ⟨bot_le,inferInstanceAs (FiniteDimensional ℂ
        (cohomologyRestriction c hc A ⊥ W bot_le p).range)⟩
    have hloc : ∀ x ∈ s, ∃ V : Opens M, x ∈ V ∧ P V := by
      intro x hx
      obtain ⟨V,hxV,hV,hfin⟩ := exists_finite_neighborhood c hc A W x (hw hx)
      let := hfin p
      exact ⟨V,hxV,hV,inferInstanceAs (FiniteDimensional ℂ
        (cohomologyRestriction c hc A V W hV p).range)⟩
    have hp : ∃ V : Opens M, s ⊆ V ∧ P V := by
      apply CompactNeighborhoodInduction.exists_open P hempty _ hs hloc
      rintro B C ⟨hb,hB⟩ ⟨hc',hC⟩ B' C' hb' hc'' ⟨L,hL,hsmall,hbig⟩
      refine ⟨(sup_le_sup hb' hc'').trans (sup_le hb hc'),?_⟩
      cases p with
      | zero =>
        exact finiteRestriction_mono c hc A 0 (sup_le_sup hb' hc'') (sup_le hb hc')
          (finiteRestriction_union_zero c hc A hb hc' hB hC)
      | succ p =>
        exact finiteRestriction_union_succ c hc A p hb hc' hB hC hb' hc''
          (ih p (Nat.lt_succ_self p) _ _ (inf_le_inf hb' hc'') L hL hsmall hbig)
    obtain ⟨V,hV,hVW,hfin⟩ := hp
    exact finiteRestriction_mono c hc A p (show U ≤ V from hu.trans hV) hVW hfin

theorem finite_of_compact_core (p : ℕ) (U W : Opens M) (h : U ≤ W)
    (s : Set M) (hs : IsCompact s) (hu : (U : Set M) ⊆ s) (hw : s ⊆ W)
    (hinj : Injective (cohomologyRestriction c hc A U W h p)) :
    FiniteDimensional ℂ (NativeOpenFlat.Cohomology c hc A W p) := by
  let := finiteRestriction_across_compact c hc A p U W h s hs hu hw
  exact FiniteDimensional.of_injective (cohomologyRestriction c hc A U W h p).rangeRestrict
    (fun _ _ he ↦ hinj (congrArg Subtype.val he))

theorem finiteOn_of_isCompact (W : Opens M) (hW : IsCompact (W : Set M)) : FiniteOn c hc A W := by
  intro p
  apply finite_of_compact_core c hc A p W W le_rfl W hW (Subset.refl _) (Subset.refl _)
  intro x y hxy
  rwa [cohomologyRestriction_refl,cohomologyRestriction_refl] at hxy

theorem ordinary_finite_compact [CompactSpace M] (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  let := finiteOn_of_isCompact c hc A ⊤ isCompact_univ p
  exact (NativeOpenFlat.topCohomologyEquiv c hc A p).finiteDimensional

end ANNS.NativeFixedIntegration
