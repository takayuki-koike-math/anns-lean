module

public import ANNS.ChapterI.EllipticSectionCutoff

/-! # Local-to-global principle for identities on compactly supported sections
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
variable [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem split_test {U V : Set M} (ho : IsOpen U) (hp : IsOpen V)
    (s : C.compatible) (hs : C.TestOn (U ∪ V) s) :
    ∃ t u,C.TestOn U t ∧ C.TestOn V u ∧ s = t + u := by
  obtain ⟨K,hK,h1,h2⟩ := hs
  have h3 : K \ V ⊆ U := fun _ hx ↦ (h1 hx.1).resolve_right hx.2
  obtain ⟨a,ha,hc,ht,hb,_⟩ := compact_cutoff (n := n) (hK.diff hp) ho h3
  let t := C.realCut ha s
  let W := interior {x | a x = 1}
  have hw : K \ W ⊆ V := fun _ hx ↦ Classical.byContradiction fun h ↦ hx.2 (hb ⟨hx.1,h⟩)
  refine ⟨t,s-t,C.realCut_test ha hc ht s,⟨K \ W,hK.diff isOpen_interior,hw,?_⟩,
    (add_sub_cancel _ _).symm⟩
  intro x hx
  rw [map_sub,sub_eq_zero]
  change C.glue s x = C.glue (C.realCut ha s) x
  rw [C.realCut_glue]
  by_cases h : x ∈ K
  · have hxw : x ∈ W := Classical.byContradiction fun hn ↦ hx ⟨h,hn⟩
    rw [show a x = 1 from interior_subset hxw,Complex.ofReal_one,one_smul]
  · rw [show C.glue s x = 0 from h2 x h,smul_zero]

theorem test_induction (P : C.compatible → Prop) (hz : P 0)
    (hadd : ∀ s t,C.TestOn univ s → C.TestOn univ t → P s → P t → P (s+t))
    (hloc : ∀ x : M,∃ U : Set M,IsOpen U ∧ x ∈ U ∧ ∀ s,C.TestOn U s → P s)
    (s : C.compatible) (hs : C.TestOn univ s) : P s := by
  obtain ⟨K,hK,_,ht⟩ := hs
  let Q := fun L : Set M ↦ ∃ U : Set M,IsOpen U ∧ L ⊆ U ∧ ∀ t,C.TestOn U t → P t
  have hq : Q K := by
    apply IsCompact.induction_on hK (p := Q)
    · refine ⟨∅,isOpen_empty,Subset.rfl,?_⟩
      intro t h
      have he : t = 0 := C.glue_injective (funext fun x ↦
        (h.zero_outside (notMem_empty x)).trans ((C.globalEvaluation x).map_zero.symm))
      rwa [he]
    · rintro _ _ h ⟨U,ho,hu,hp⟩
      exact ⟨U,ho,h.trans hu,hp⟩
    · rintro _ _ ⟨U,ho,hu,hp⟩ ⟨V,hv,hv',hp'⟩
      refine ⟨U ∪ V,ho.union hv,union_subset_union hu hv',?_⟩
      intro t h
      obtain ⟨a,b,ha,hb,rfl⟩ := C.split_test ho hv t h
      exact hadd a b (ha.mono (subset_univ _)) (hb.mono (subset_univ _)) (hp _ ha) (hp' _ hb)
    · intro x _
      obtain ⟨U,ho,hx,hp⟩ := hloc x
      exact ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx),U,ho,Subset.rfl,hp⟩
  obtain ⟨U,_,hu,hp⟩ := hq
  exact hp s ⟨K,hK,hu,ht⟩

end ANNS.SmoothBundle.CoordinateCover
