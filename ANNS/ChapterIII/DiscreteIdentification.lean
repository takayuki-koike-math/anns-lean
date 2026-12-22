module

public import ANNS.ChapterIII.DiscreteAdjoin

/-! # Proper identifications of a discrete set, respecting a neighborhood cover

The marked points downstairs can be specified independently of the identified
points. A simplex downstairs lies in the image of a single old simplex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open OpenCurve TopologicalSpace CWBridge

/-- Every prescribed neighborhood cover admits a subordinate triangulation. -/
def Fine (X : Type) [TopologicalSpace X] : Prop :=
  ∀ V : X → Set X, (∀ x, V x ∈ 𝓝 x) →
    ∃ ι : Type, ∃ T : Triangulation X ι, Subordinate T V

/-- We may also prescribe vertices on any set locally finite on compacta. -/
def Marked (X : Type) [TopologicalSpace X] : Prop :=
  ∀ V : X → Set X, (∀ x, V x ∈ 𝓝 x) → ∀ S : Set X, Sparse S →
    ∃ ι : Type, ∃ T : Triangulation X ι, Subordinate T V ∧
    ∀ z ∈ S, ∃ i : ι, (T.homeomorph z).val ∈ closedFace {i}

theorem Marked.fine (h : Marked X) : Fine X := by
  intro V hv
  obtain ⟨ι,T,hT,_⟩ := h V hv ∅ (fun _ _ => finite_empty.subset inter_subset_left)
  exact ⟨ι,T,hT⟩

theorem Fine.triangulable (h : Fine X) : Triangulable X := by
  obtain ⟨ι,T,_⟩ := h (fun _ => univ) (fun _ => Filter.univ_mem)
  exact ⟨ι,⟨T⟩⟩

theorem Sparse.mono {S Z : Set X} (hs : Sparse S) (he : Z ⊆ S) : Sparse Z :=
  fun K hk => (hs K hk).subset (fun _ hx => ⟨he hx.1,hx.2⟩)

variable {Y : Type} [TopologicalSpace Y] {f : X → Y}

theorem Sparse.image {S : Set X} (hs : Sparse S) (hp : IsProperMap f) :
    Sparse (f '' S) := by
  intro K hk
  rw [← image_inter_preimage]
  exact (hs _ (hp.isCompact_preimage hk)).image f

theorem Sparse.preimage {S : Set Y} {C : Set X} (hs : Sparse S) (hc : Continuous f)
    (hd : Sparse C) (he : ∀ x y, f x = f y → x ≠ y → x ∈ C) :
    Sparse (f ⁻¹' S) := by
  intro K hk
  have hf : (f '' ((f ⁻¹' S ∩ K) \ C)).Finite := by
    refine (hs _ (hk.image hc)).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.1.1,x,hx.1.2,rfl⟩
  have hi : InjOn f ((f ⁻¹' S ∩ K) \ C) :=
    fun x hx y _ e => by_contra fun hn => hx.2 (he x y e hn)
  refine ((hd _ hk).union (hf.of_finite_image hi)).subset ?_
  intro x hx
  by_cases h : x ∈ C
  · exact Or.inl ⟨h,hx.2⟩
  exact Or.inr ⟨hx,h⟩

theorem sparse_frontier_of_preimage (hp : IsProperMap f) (ho : Surjective f)
    {Z : Set Y} (hz : IsClosed Z) (hf : Sparse (frontier (f ⁻¹' Z))) :
    Sparse (frontier Z) := by
  refine (hf.image hp).mono ?_
  have hclosed : IsClosed (f '' closure (f ⁻¹' Zᶜ)) := hp.isClosedMap _ isClosed_closure
  have hsub : closure Zᶜ ⊆ f '' closure (f ⁻¹' Zᶜ) := by
    apply closure_minimal _ hclosed
    intro y hy
    obtain ⟨x,rfl⟩ := ho y
    exact ⟨x,subset_closure hy,rfl⟩
  intro y hy
  have hm := hz.frontier_subset hy
  have hb : y ∈ closure Zᶜ := by rw [closure_compl]; exact hy.2
  obtain ⟨x,hx,rfl⟩ := hsub hb
  rw [preimage_compl,closure_compl] at hx
  exact ⟨x,⟨subset_closure hm,hx⟩,rfl⟩

theorem Marked.transport (h : Marked X) (e : X ≃ₜ Y) : Marked Y := by
  intro V hv S hs
  obtain ⟨ι,T,ht,hm⟩ := h (fun x => e ⁻¹' V (e x))
    (fun x => e.continuous.continuousAt (hv (e x))) _ (hs.image e.symm.isProperMap)
  let U : Triangulation Y ι := ⟨T.complex,e.symm.trans T.homeomorph,T.locallyFinite⟩
  refine ⟨ι,U,?_,fun z hz => hm _ ⟨z,hz,rfl⟩⟩
  intro s
  obtain ⟨x,hx⟩ := ht s
  refine ⟨e x,?_⟩
  intro y hy
  exact (e.apply_symm_apply y) ▸ (show e (e.symm y) ∈ V (e x) from hx hy)

theorem Fine.descend [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [WeaklyLocallyCompactSpace Y] (h : Fine X)
    (hp : IsProperMap f) (ho : Surjective f) {C : Set X}
    (hd : Sparse C) (he : ∀ x y, f x = f y → x ≠ y → x ∈ C) :
    Marked Y := by
  intro V hv S hs
  let Z := C ∪ f ⁻¹' S
  have hz : Sparse Z := hd.union (hs.preimage hp.continuous hd he)
  obtain ⟨W,hw,hw'⟩ := hz.separation
  obtain ⟨ι,T,hT⟩ := h (fun x => W x ∩ f ⁻¹' V (f x))
    (fun x => Filter.inter_mem (hw x) (hp.continuous.continuousAt (hv (f x))))
  have hsmall : Simultaneous.Small T Z := by
    intro s t x hx y hy hx' hy' h
    obtain ⟨u,hu⟩ := hT s
    obtain ⟨v,hv⟩ := hT t
    obtain ⟨z,hz,hz'⟩ := h
    exact hw' u v x hx y hy (hu hx').1 (hv hy').1 ⟨z,(hu hz).1,(hv hz').1⟩
  obtain ⟨U,hu,hm⟩ := Simultaneous.triangulate hsmall f hp ho
    (fun x y e hn => Or.inl (he x y e hn))
  refine ⟨_,U,?_,?_⟩
  · intro s
    obtain ⟨t,ht⟩ := hu s
    obtain ⟨x,hx⟩ := hT t
    refine ⟨f x,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := ht hy
    exact (hx hz).2
  intro y hy
  obtain ⟨x,rfl⟩ := ho y
  exact ⟨_,hm x (Or.inr hy)⟩

end ANNS.ChapterIII.Triangulations
