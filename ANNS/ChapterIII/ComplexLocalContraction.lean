module

public import ANNS.ChapterIII.DescentGerm
public import ANNS.ChapterIII.AtlasContractible

/-! # Local contractibility of complex spaces, including their singular points -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent


variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem factor_null {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Z] (f : C(X,Z)) (g : C(Z,Y)) {j : C(X,Y)}
    (he : ∀ x,g (f x) = j x) : j.Nullhomotopic := by
  obtain ⟨p,hp⟩ := (contractible_iff_id_nullhomotopic Z).mp inferInstance
  have h := (ContinuousMap.Homotopic.refl g).comp (hp.comp (ContinuousMap.Homotopic.refl f))
  have e : g.comp ((ContinuousMap.id Z).comp f) = j := ContinuousMap.ext he
  rw [e] at h
  exact ⟨g p,h⟩

theorem contract_at {x : X} {U : Opens X} (hx : x ∈ U)
    {j : U → E} (he : IsEmbedding j) (hr : LocalRetraction (range j) (j ⟨x,hx⟩))
    (V : Set X) (hv : V ∈ 𝓝 x) :
    ∃ W,∃ h : W ⊆ V,W ∈ 𝓝 x ∧ (ContinuousMap.inclusion h).Nullhomotopic := by
  let p : U := ⟨x,hx⟩
  have hn : (Subtype.val : U → X) ⁻¹' V ∈ 𝓝 p := continuous_subtypeVal.continuousAt hv
  rw [he.nhds_eq_comap] at hn
  obtain ⟨B,hb,hi⟩ := Filter.mem_comap.mp hn
  obtain ⟨D,hd,g,hg,hm,hg'⟩ := hr _ hb
  obtain ⟨r,hpos,hu⟩ := Metric.mem_nhds_iff.mp (inter_mem hb hd)
  let K := ball (j p) r
  let W := (Subtype.val : U → X) '' (j ⁻¹' K)
  have hw : W ∈ 𝓝 x := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
    (show j ⁻¹' K ∈ 𝓝 p from he.continuous.continuousAt (ball_mem_nhds _ hpos))
  have hvw : W ⊆ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact hi (hu hy).1
  let e := he.toHomeomorph
  have ha (y : K) : g y.val ∈ B ∩ range j := hm (hu y.property).2
  let b : K → range j := fun y => ⟨g y.val,(ha y).2⟩
  have hb' : Continuous b := (hg.comp_continuous continuous_subtypeVal
    (fun y : K => (hu y.property).2)).subtype_mk _
  have hb'' (y : K) : (e.symm (b y)).val ∈ V := by
    apply hi
    have ht : j (e.symm (b y)) = g y.val := congrArg Subtype.val (e.apply_symm_apply (b y))
    rw [mem_preimage,ht]
    exact (ha y).1
  let F : C(K,V) := ⟨fun y => ⟨_,hb'' y⟩,(continuous_subtypeVal.comp
    (e.symm.continuous.comp hb')).subtype_mk _⟩
  have hw' (y : W) : y.val ∈ U := by obtain ⟨z,_,hz⟩ := y.property;exact hz ▸ z.property
  let d (y : W) : U := ⟨_,hw' y⟩
  have hf (y : W) : j (d y) ∈ K := by
    obtain ⟨z,hz,hzy⟩ := y.property
    exact (show z = d y from Subtype.ext hzy) ▸ hz
  let f : C(W,K) := ⟨fun y => ⟨_,hf y⟩,(he.continuous.comp
    (continuous_subtypeVal.subtype_mk hw')).subtype_mk _⟩
  let _ : ContractibleSpace K := (convex_ball (j p) r).contractibleSpace ⟨_,mem_ball_self hpos⟩
  refine ⟨W,hvw,hw,factor_null f F ?_⟩
  intro y
  have hs : b (f y) = e (d y) := Subtype.ext
    (hg' ⟨(hu (hf y)).2,mem_range_self (d y)⟩)
  exact Subtype.ext (congrArg (Subtype.val : U → X) ((congrArg e.symm hs).trans (e.symm_apply_apply (d y))))

open ANNS.ChapterII.Ringed ComplexGeometry AnalyticGeometry

/-- No dimension bound, isolated-singularity assumption or triangulation. -/
theorem locally_contractible {R : LocRingSpC} (h : IsComplexSpace R) :
    LocallyContractibleSpace R.space := by
  intro x
  obtain ⟨p⟩ := Potentials.patch_exists h x
  apply contract_at p.mem p.pres.embedding
  rw [← p.range_eq]
  exact retract_germ p.center (p.analytic _ p.center)

end ANNS.ChapterIII.Descent
