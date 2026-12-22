module

public import ANNS.ChapterIII.WeierstrassJoinPanels
public import ANNS.ChapterIII.SimplicialComplement
public import ANNS.ChapterIII.LocallyFinitePanels

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation X ι} {U : Triangulation Y κ} {f : Y → X} {B : Set ι}

open CWBridge
variable [T2Space X] [T2Space Y]

omit [T2Space X] in
theorem patch_mark (T : Triangulation X ι) (s : Finset ι) : OnFaces T (patch T s) := by
  refine ⟨(Riemann.isCompact_closedFace s).isClosed.preimage
    (continuous_subtypeVal.comp T.homeomorph.continuous),?_⟩
  rintro x y ⟨r,hx,hy⟩ hm
  exact closedFace_mono (hx.mono hm) hy.1

omit [T2Space X] [T2Space Y] in
theorem Replacement.pull_patch (h : Replacement T U f B) (s : Finset ι) :
    OnFaces U (f ⁻¹' patch T s) :=
  ⟨(patch_mark T s).closed.preimage h.cont,fun hxy => (patch_mark T s).shared (h.refines hxy)⟩

omit [T2Space X] in
theorem Replacement.covers (h : Replacement T U f B) (x : X) :
    ∃ (s : Finset κ) (t : Finset ι), s ∈ insert ∅ U.complex.faces ∧
      t ∈ insert ∅ T.complex.faces ∧ Realized T U f B s t ∧
      ∃ w ∈ closedFace (joinLabel s t), Matches T U f B x w := by
  obtain ⟨r,hr,hx⟩ := exists_face (T.homeomorph x).property
  let l := r.filter fun i => i ∈ B
  let t := r.filter fun i => i ∉ B
  have hl : l ⊆ r := Finset.filter_subset _ _
  have ht : t ⊆ r := Finset.filter_subset _ _
  have ho : ∀ i ∈ t, i ∉ B := fun _ hi => (Finset.mem_filter.mp hi).2
  by_cases hout : t.Nonempty
  · have htf := (T.complex.isRelLowerSet_faces hr).2 ht hout
    by_cases hin : l.Nonempty
    · obtain ⟨a,u,v,hu,hv,he⟩ := split_carrier hx B hin hout
      let p := T.homeomorph.symm ⟨u,r,hr,closedFace_mono hl hu.1⟩
      have hp : (T.homeomorph p).val = u := by simp [p]
      have hm : p ∈ range f := by
        rw [h.full p,hp]
        intro i hi
        exact hu.1.2.1 _ fun hit => hi (Finset.mem_filter.mp hit).2
      obtain ⟨y,hy⟩ := hm
      have hu' : (T.homeomorph (f y)).val = u := by rw [hy,hp]
      obtain ⟨s,hs,hs'⟩ := exists_face (U.homeomorph y).property
      have hm' : f y ∈ patch T r := by
        change (T.homeomorph (f y)).val ∈ closedFace r
        rw [hu']
        exact closedFace_mono hl hu.1
      refine ⟨s,t,mem_insert_of_mem _ hs,mem_insert_of_mem _ htf,
        h.mixed_panel hs htf ho hr ht ((h.pull_patch r).patch_subset hs' hm'),
        _,join_mem a.property hs'.1 hv.1,h.mixed_point y ?_ a.property.1 ?_⟩
      · exact fun i hi => hv.1.2.1 _ (fun hit => ho i hit hi)
      rw [hu',he]
    have hf : ∀ i ∈ r, i ∉ B := fun i hi hh => hin ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
    exact ⟨∅,r,mem_insert _ _,mem_insert_of_mem _ hr,upper_panel hr hf,_,
      join_right hx.1,upper_point fun i hi => hx.1.2.1 i fun hit => hf i hit hi⟩
  have hm : x ∈ range f := (h.full x).mpr fun i hi =>
    hx.1.2.1 i fun hit => hout ⟨i,Finset.mem_filter.mpr ⟨hit,hi⟩⟩
  obtain ⟨y,rfl⟩ := hm
  obtain ⟨s,hs,hz⟩ := (U.homeomorph y).property
  exact ⟨s,∅,mem_insert_of_mem _ hs,mem_insert _ _,h.lower_panel hs,_,
    join_left hz,h.lower_point y⟩

/-- Extend an arbitrary prescribed triangulation of a full subcomplex.
Only the open-face condition is imposed on the new parametrization. -/
theorem Replacement.extend [CompactSpace X] [CompactSpace Y]
    (h : Replacement T U f B) :
    ∃ V : Triangulation X (κ ⊕ ι),
      (∀ x, Matches T U f B x (V.homeomorph x).val) ∧
      (∀ y, (V.homeomorph (f y)).val = joinWeight 1 (U.homeomorph y).val 0) ∧
      ∀ {x y}, Shared V x y → Shared T x y := by
  let H := (insert ∅ U.complex.faces) ×ˢ (insert ∅ T.complex.faces)
  let P := {l : Finset κ × Finset ι | l ∈ H ∧ Realized T U f B l.1 l.2}
  have hU : U.complex.faces.Finite := U.finite_faces
  have hT : T.complex.faces.Finite := T.finite_faces
  have hf : P.Finite := ((hU.insert ∅).prod (hT.insert ∅)).subset fun _ hp => hp.1
  let _ := hf.fintype
  let s := fun p : P => joinLabel p.val.1 p.val.2
  choose D top co c g hc hg hr hm using fun p : P => p.property.2
  let := top
  let := co
  have cover (x : X) : ∃ p a, g p a = x := by
    obtain ⟨s,t,hs,ht,hp,w,hw,hx⟩ := h.covers x
    let p : P := ⟨⟨s,t⟩,⟨hs,ht⟩,hp⟩
    obtain ⟨d,hd⟩ := show w ∈ range (c p) by rw [hr]; exact hw
    exact ⟨p,d,(Matches.eq_iff h (hm p d) hx).mpr hd⟩
  have hl : LocallyFinite (fun p => range (g p)) :=
    fun _ => ⟨univ,Filter.univ_mem,Set.toFinite _⟩
  obtain ⟨V,_,hv⟩ := PanelGluing.assemble (D := D) s c hc hr g hg hl cover
    (fun p q a b => Matches.eq_iff h (hm p a) (hm q b))
  have he (x : X) : Matches T U f B x (V.homeomorph x).val := by
    obtain ⟨p,d,rfl⟩ := cover x
    rw [hv]
    exact hm p d
  exact ⟨V,he,fun y => (Matches.eq_iff h (he _) (h.lower_point y)).mp rfl,
    fun {x y} e => Matches.shared h (he x) (he y) (shared_zeros.mp e)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
