module

public import ANNS.ChapterIII.HardyIdentification

/-! # ANNS III.1, (113)–(117). Holomorphic dependence of all the Taylor coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

theorem regular_unitary (L : UnitaryMap ι) (hf : RegularOn K r f) :
    RegularOn K r (fun p ↦ f (p.1,L p.2)) := by
  intro p hp
  have hw : L p.2 ∈ closedBall 0 r := by simpa [mem_closedBall] using hp.2
  exact (hf (p.1,L p.2) ⟨hp.1,hw⟩).comp (f := fun p : E × W ι ↦ (p.1,L p.2))
    (analyticAt_fst.prod ((L.analyticAt _).comp (f := Prod.snd) analyticAt_snd))

theorem norm_unitary [CompactSpace ↥K] (hr : 0 < r) (L : UnitaryMap ι)
    (hf : RegularOn K r f) : ‖ofAnalytic hr (regular_unitary L hf)‖ = ‖ofAnalytic hr hf‖ := by
  rw [← Submodule.norm_coe,← Submodule.norm_coe,ContinuousMap.norm_eq_iSup_norm,
    ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun z ↦ ?_
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (trace_sq hr.le (slice_regular (regular_unitary L hf) z.property)).trans
    ((energy_rotate r (fun w ↦ f (z.val,w)) L).trans
      (trace_sq hr.le (slice_regular hf z.property)).symm)

theorem analytic_truncation {c : E → (ι → ℕ) → ℂ}
    (h : ∀ a, AnalyticOnNhd ℂ (fun z ↦ c z a) K) (T : Finset ℕ) :
    RegularOn K r (fun p ↦ truncation (c p.1) T p.2) := by
  intro p hp
  refine Finset.analyticAt_fun_sum T (f := fun k (p : E × W ι) ↦ block (c p.1) k p.2) fun k _ ↦ ?_
  refine Finset.analyticAt_fun_sum (indices ι k) (f := fun a (p : E × W ι) ↦ c p.1 a * mono a p.2)
    fun a _ ↦ ?_
  refine ((h a p.1 hp.1).comp (f := Prod.fst) analyticAt_fst).mul ?_
  refine Finset.analyticAt_fun_prod Finset.univ (f := fun i (p : E × W ι) ↦ p.2 i ^ (a i))
    fun i _ ↦ ?_
  exact (((EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt p.2).comp (f := Prod.snd) analyticAt_snd).pow _

variable [CompactSpace ↥K] [FiniteDimensional ℂ E]

theorem analytic_boundary (hr : 0 < r) (hf : RegularOn K r f) :
    ∃ F : E → C(S ι,ℂ), AnalyticOnNhd ℂ F K ∧
      ∀ z : K, F z.val = boundary hr.le (slice_regular hf z.property) := by
  obtain ⟨U,V,hU,_,hKU,hV,hF⟩ := generalized_tube_lemma
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥K))
    (isCompact_closedBall (0 : W ι) r) (isOpen_analyticAt ℂ f) (fun p hp ↦ hf p hp)
  have ha : RegularOn U r f := fun p hp ↦ hF (a := p) ⟨hp.1,hV hp.2⟩
  let b (x : E) (t : S ι) := f (x,r • t.val)
  have hc : ContinuousOn (fun p : E × S ι ↦ b p.1 p.2) (U ×ˢ univ) :=
    ha.continuousOn.comp (f := fun p : E × S ι ↦ (p.1,r • p.2.val))
      (by fun_prop) (fun p hp ↦ ⟨hp.1,sphere_mem hr.le p.2⟩)
  have hd (t : S ι) : DifferentiableOn ℂ (fun x ↦ b x t) U :=
    (ha.comp (f := fun x ↦ (x,r • t.val)) (analyticOnNhd_id.prod analyticOnNhd_const)
      (fun _ hx ↦ ⟨hx,sphere_mem hr.le t⟩)).differentiableOn
  obtain ⟨F,hA,he⟩ := Oka.Cauchy.Families.lift (Oka.Cauchy.families E) hU b hc hd
  exact ⟨F,hA.mono hKU,fun z ↦ ContinuousMap.ext (he z.val (hKU z.property))⟩

theorem analytic_coefficients [Nonempty ι] (hr : 0 < r) (hf : RegularOn K r f) :
    ∃ c : E → (ι → ℕ) → ℂ, (∀ a, AnalyticOnNhd ℂ (fun z ↦ c z a) K) ∧
      ∀ z ∈ K, ∀ P, HasFPowerSeriesAt (fun w ↦ f (z,w)) P 0 → c z = coefficients P := by
  obtain ⟨F,hF,he⟩ := analytic_boundary hr hf
  refine ⟨fun z a ↦ coefficient r a (traceL r (F z)),fun a z hz ↦
    (((coefficient r a).comp (traceL r)).analyticAt _).comp (hF z hz),?_⟩
  intro z hz P hP
  funext a
  exact (congrArg ((coefficient r a).comp (traceL r)) (he ⟨z,hz⟩)).trans
    (trace_coefficient hr (slice_regular hf hz) hP a)

end ANNS.ChapterIII.Hardy
