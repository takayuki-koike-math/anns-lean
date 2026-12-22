module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-! # Extending a sheet over the closure of a stratum

A finite proper map need not be a covering on the boundary. Local
connectedness of the approaching pieces rules out two different limits
of a single sheet in a boundary fiber.
-/

@[expose] public section

open Set Filter Topology

namespace ANNS.ChapterIII.Triangulations

/-- A continuous section extends over the closure when arbitrarily small
neighborhoods of each point cut out preconnected pieces of the stratum.
The conclusion only concerns the extension on the closure. -/
theorem extend_finite_section {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {p : X → Y} (hp : IsProperMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) {S : Set Y} {f : Y → X}
    (hc : ContinuousOn f S) (hs : ∀ y ∈ S, p (f y) = y)
    (hn : ∀ y ∈ closure S, ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ S)) :
    ∃ g : Y → X, ContinuousOn g (closure S) ∧ EqOn g f S ∧
      ∀ y ∈ closure S, p (g y) = y := by
  classical
  have unique (y : Y) (hy : y ∈ closure S) (x z : X)
      (hx : x ∈ closure (f '' S)) (hz : z ∈ closure (f '' S))
      (ex : p x = y) (ez : p z = y) : x = z := by
    by_contra hne
    have hk : IsCompact ((p ⁻¹' {y}) \ {x}) := by
      apply Set.Finite.isCompact
      exact (hf y).subset (fun _ h => h.1)
    obtain ⟨A,B,oa,ob,ha,hb,hd⟩ :=
      hk.separation_of_notMem (show x ∉ (p ⁻¹' {y}) \ {x} from fun h => h.2 rfl)
    have hU : (p '' (A ∪ B)ᶜ)ᶜ ∈ 𝓝 y := by
      apply (hp.isClosedMap _ (oa.union ob).isClosed_compl).isOpen_compl.mem_nhds
      rintro ⟨w,hw,ew⟩
      by_cases he : w = x
      · exact hw (Or.inr (he.symm ▸ hb))
      exact hw (Or.inl (ha ⟨ew,he⟩))
    obtain ⟨V,hV,hsub,hconn⟩ := hn y hy _ hU
    have cover : f '' (V ∩ S) ⊆ A ∪ B := by
      rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
      exact Classical.byContradiction fun h => hsub ht ⟨f t,h,hs t ht'⟩
    have meets (w : X) (hw : w ∈ closure (f '' S)) (ew : p w = y)
        (D : Set X) (hD : D ∈ 𝓝 w) : (f '' (V ∩ S) ∩ D).Nonempty := by
      have hv : p ⁻¹' V ∈ 𝓝 w :=
        hp.continuous.continuousAt (show V ∈ 𝓝 (p w) by rwa [ew])
      obtain ⟨_,⟨h₁,h₂⟩,t,ht,rfl⟩ := mem_closure_iff_nhds.mp hw _ (inter_mem hv hD)
      have htV : p (f t) ∈ V := h₁
      rw [hs t ht] at htV
      exact ⟨f t,⟨t,⟨htV,ht⟩,rfl⟩,h₂⟩
    obtain ⟨_,_,hu,hv⟩ := (hconn.image f (hc.mono inter_subset_right)) A B oa ob cover
      (meets z hz ez A (oa.mem_nhds (ha ⟨ez,Ne.symm hne⟩)))
      (meets x hx ex B (ob.mem_nhds hb))
    exact disjoint_left.mp hd hu hv
  have onto : closure S ⊆ p '' closure (f '' S) := by
    apply closure_minimal _ (hp.isClosedMap _ isClosed_closure)
    exact fun y hy => ⟨f y,subset_closure (mem_image_of_mem f hy),hs y hy⟩
  have lift (y : Y) (hy : y ∈ closure S) : ∃ x ∈ closure (f '' S), p x = y := onto hy
  let g (y : Y) := if h : y ∈ closure S then (lift y h).choose else f y
  have hg (y : Y) (hy : y ∈ closure S) : g y ∈ closure (f '' S) ∧ p (g y) = y := by
    rw [show g y = (lift y hy).choose from dite_eq_left hy]
    exact (lift y hy).choose_spec
  refine ⟨g,?_,?_,fun y hy => (hg y hy).2⟩
  · intro y hy
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hU
    have hv : (p '' (closure (f '' S) ∩ Wᶜ))ᶜ ∈ 𝓝 y := by
      apply (hp.isClosedMap _ (isClosed_closure.inter ho.isClosed_compl)).isOpen_compl.mem_nhds
      rintro ⟨z,⟨hz,hnz⟩,ez⟩
      exact hnz ((unique y hy (g y) z (hg y hy).1 hz (hg y hy).2 ez) ▸ hx)
    refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hv) self_mem_nhdsWithin) ?_
    rintro t ⟨ht,ht'⟩
    exact hw (Classical.byContradiction fun h => ht ⟨g t,⟨(hg t ht').1,h⟩,(hg t ht').2⟩)
  · intro y hy
    have h := hg y (subset_closure hy)
    exact unique y (subset_closure hy) _ _ h.1 (subset_closure (mem_image_of_mem f hy))
      h.2 (hs y hy)

end ANNS.ChapterIII.Triangulations
