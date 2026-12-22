module

public import ANNS.ChapterIII.PartialPanels

/-! # Carrier and stars under a relative subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge

variable {σ τ : Finset (Finset ι)} {s t : Finset ι}
    {w z : Finset ι → ℝ} {D : Set ι}

open Descent

variable [Nonempty X] {T : Triangulation X ι} {U : Triangulation X X}
    {x y : X} {r : Finset X}


theorem exists_interior {A : Type} {V : Triangulation X A}
    {r : Finset A} (hr : r ∈ V.complex.faces) :
    ∃ x, Carried (V.homeomorph x).val r := ⟨_,mark_carried V hr⟩

theorem Step.obtain_flag (h : Step T D U) (hx : Carried (U.homeomorph x).val r) :
    ∃ σ w, Flag D σ ∧ (∀ t ∈ σ, t ∈ T.complex.faces) ∧ Carried w σ ∧
      (T.homeomorph x).val = mean σ w ∧ (U.homeomorph x).val = push (mark T) σ w ∧
      r = σ.image (mark T) := by
  obtain ⟨σ,w,hg,hf,hw,ht,hu⟩ := h x
  refine ⟨σ,w,hg,hf,hw,ht,hu,hx.unique ?_⟩
  rw [hu]
  exact push_carried ((mark_inj T).mono (fun _ h => hf _ h)) hw

omit [Nonempty X] in
theorem sub_old (h : Flag D σ) (hw : Carried w σ)
    (he : (T.homeomorph x).val = mean σ w) (hx : x ∈ patch T s) :
    ∀ t ∈ σ, t ⊆ s := by
  intro t ht i hi
  by_contra hn
  exact (h.positive hw.2 ht hi).ne' ((congrFun he.symm i).trans (hx.2.1 i hn))

theorem containment {T : Triangulation X ι}
    (ha : ∀ t ∈ σ, t ∈ T.complex.faces) (hb : ∀ t ∈ τ, t ∈ T.complex.faces)
    (he : σ.image (mark T) ⊆ τ.image (mark T)) : σ ⊆ τ := by
  intro a hs
  obtain ⟨b,hb',he⟩ := Finset.mem_image.mp (he (Finset.mem_image_of_mem _ hs))
  exact (mark_inj T (hb _ hb') (ha _ hs) he) ▸ hb'

theorem Step.contained (h : Step T D U) (hx : Carried (U.homeomorph x).val r)
    (hs : x ∈ patch T s) : patch U r ⊆ patch T s := by
  obtain ⟨σ,w,hg,hf,hw,ht,_,hr⟩ := h.obtain_flag hx
  intro y hy
  obtain ⟨r',_,hy'⟩ := carrier_exists hy
  obtain ⟨τ,z,hg',hf',hz,ht',_,hr'⟩ := h.obtain_flag hy'
  have hsub := hy'.mono hy
  rw [hr,hr'] at hsub
  change (T.homeomorph y).val ∈ closedFace s
  rw [ht']
  exact hg'.face hz.1 fun _ ht'' => sub_old hg hw ht hs _ (containment hf' hf hsub ht'')

theorem Step.shared (h : Step T D U) (he : Shared U x y) : Shared T x y := by
  obtain ⟨r,hx,hy⟩ := he
  obtain ⟨s,_,hs⟩ := exists_face (T.homeomorph x).property
  obtain ⟨t,_,ht⟩ := exists_face (T.homeomorph y).property
  have he := Finset.Subset.antisymm
    (ht.mono (h.contained hx hs.1 hy.1)) (hs.mono (h.contained hy ht.1 hx.1))
  exact ⟨s,hs,he ▸ ht⟩

theorem Step.eligible (h : Step T D U)
    (hs : s ∈ T.complex.faces) (hr : r ∈ U.complex.faces) (hi : mark T s ∈ r) :
    ∃ t ∈ T.complex.faces, s ⊆ t ∧ patch U r ⊆ patch T t := by
  obtain ⟨x,hx⟩ := exists_interior hr
  obtain ⟨t,ht,ht'⟩ := (T.homeomorph x).property
  have hc := h.contained hx ht'
  obtain ⟨σ,w,hg,hf,hw,he,_,e⟩ := h.obtain_flag hx
  rw [e] at hi
  obtain ⟨s',hs',e⟩ := Finset.mem_image.mp hi
  obtain rfl := mark_inj T (hf _ hs') hs e
  exact ⟨t,ht,sub_old hg hw he ht' _ hs',hc⟩

def Anchored (U : Triangulation X X) : Prop :=
  ∀ i, {i} ∈ U.complex.faces → (U.homeomorph i).val ∈ closedFace {i}

theorem Step.anchored (h : Step T D U) : Anchored U := by
  intro i hi
  obtain ⟨x,hx⟩ := exists_interior hi
  obtain ⟨σ,w,hg,hf,hw,he,_,e⟩ := h.obtain_flag hx
  obtain ⟨s,hs⟩ := hw.nonempty
  have hm (t : Finset ι) (ht : t ∈ σ) : mark T t = i :=
    Finset.mem_singleton.mp (e.symm ▸ Finset.mem_image_of_mem _ ht)
  have hσ : σ = {s} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hs,fun t ht => mark_inj T (hf _ ht) (hf _ hs) ((hm _ ht).trans (hm _ hs).symm)⟩
  have h₁ : w s = 1 := by simpa only [hσ,Finset.sum_singleton] using hw.1.2.2
  have h₂ : x = i := by
    refine Eq.trans ?_ (hm _ hs)
    apply T.homeomorph.injective
    apply Subtype.ext
    rw [he,mark_value T (hf _ hs)]
    funext j
    simp [mean,hσ,h₁]
  exact h₂ ▸ hx.1

omit [Nonempty X] in
theorem Anchored.closed (h : Anchored U) (hr : r ∈ U.complex.faces) {v : X} (hv : v ∈ r) :
    v ∈ patch U r := by
  have hs := Finset.singleton_subset_iff.mpr hv
  exact closedFace_mono hs (h v ((U.complex.isRelLowerSet_faces hr).2 hs
    (Finset.singleton_nonempty _)))

theorem Anchored.mark_vertex (h : Anchored U) {v : X} (hv : {v} ∈ U.complex.faces) :
    mark U {v} = v :=
  U.homeomorph.injective (Subtype.ext (single_unique (mark_carried U hv).1 (h _ hv)))

end Adaptive
end ANNS.ChapterIII.Triangulations
