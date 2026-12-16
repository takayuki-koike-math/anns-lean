module

public import ANNS.ChapterII.CompactFrechetCofinal

/-! # II.3.118. A single locally compact metrizable neighborhood suffices

The open embedding supplies a metric and relatively compact neighborhoods
only where needed. We retain compact sets within the open neighborhood.
If the ambient space is Hausdorff, they also control closures taken there.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Along

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable {Z : Set X} {F : AbSheaf X}


variable {Y : Type u} [TopologicalSpace Y]

def SmallerInside (f : Y → X) (Q P : Stage Z F) : Prop :=
  ∃ (r : Refinement P.family Q.family) (K : Q.index → Set Y), ∀ i,
    IsCompact (K i) ∧ (Q.family i : Set X) ⊆ f '' K i ∧
      f '' K i ⊆ (P.family (r.index i) : Set X)

theorem SmallerInside.smaller [T2Space X] {f : Y → X} (hf : Continuous f) {Q P : Stage Z F}
    (h : SmallerInside f Q P) : Smaller Q P := by
  obtain ⟨r,K,hK⟩ := h
  have := Q.finite
  have hc (i : Q.index) := (hK i).1.image hf
  have ha := isCompact_iUnion hc
  have hb : (Q.area : Set X) ⊆ ⋃ i, f '' K i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i,(hK i).2.1 hi⟩
  have ht := closure_minimal hb ha.isClosed
  refine ⟨ha.of_isClosed_subset isClosed_closure ht,?_,r,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht hx)
    exact Opens.mem_iSup.mpr ⟨r.index i,(hK i).2.2 hi⟩
  · intro i
    have he := closure_minimal (hK i).2.1 (hc i).isClosed
    exact ⟨(hc i).of_isClosed_subset isClosed_closure he,he.trans (hK i).2.2⟩

/-- For a Hausdorff neighborhood (with no ambient separation requirement),
the closure conclusions hold inside the neighborhood. -/
theorem SmallerInside.closures [T2Space Y] {f : Y → X} (hf : Function.Injective f)
    {Q P : Stage Z F} (h : SmallerInside f Q P) :
    IsCompact (closure (f ⁻¹' (Q.area : Set X))) ∧
    closure (f ⁻¹' (Q.area : Set X)) ⊆ f ⁻¹' (P.area : Set X) ∧
    ∃ r : Refinement P.family Q.family, ∀ j,
      IsCompact (closure (f ⁻¹' (Q.family j : Set X))) ∧
      closure (f ⁻¹' (Q.family j : Set X)) ⊆ f ⁻¹' (P.family (r.index j) : Set X) := by
  obtain ⟨r,K,hK⟩ := h
  have := Q.finite
  have hi (i : Q.index) : f ⁻¹' (Q.family i : Set X) ⊆ K i := by
    intro y hy
    obtain ⟨z,hz,e⟩ := (hK i).2.1 hy
    exact hf e ▸ hz
  have hc (i : Q.index) := (hK i).1
  have ha := isCompact_iUnion hc
  have hb : f ⁻¹' (Q.area : Set X) ⊆ ⋃ i, K i := by
    intro y hy
    obtain ⟨i,he⟩ := Opens.mem_iSup.mp (show f y ∈ Q.area from hy)
    exact Set.mem_iUnion.mpr ⟨i,hi i he⟩
  have ht := closure_minimal hb ha.isClosed
  refine ⟨ha.of_isClosed_subset isClosed_closure ht,?_,r,?_⟩
  · intro y hy
    obtain ⟨i,he⟩ := Set.mem_iUnion.mp (ht hy)
    exact Opens.mem_iSup.mpr ⟨r.index i,(hK i).2.2 ⟨y,he,rfl⟩⟩
  · intro i
    have he := closure_minimal (hi i) (hc i).isClosed
    exact ⟨(hc i).of_isClosed_subset isClosed_closure he,
      fun y hy ↦ (hK i).2.2 ⟨y,he hy,rfl⟩⟩

section Metric

variable {M : Type u} [MetricSpace M] {f : M → X}

theorem local_step [LocallyCompactSpace M] (hf : Topology.IsOpenEmbedding f)
    (hs : Z ⊆ Set.range f) (hZ : IsCompact Z) (h : definition_3_111 Z F)
    (P : Stage Z F) (δ : ℝ) (hd : 0 < δ) :
    ∃ Q : Stage Z F, SmallerInside f Q P ∧
      ∀ j, ∃ z ∈ f ⁻¹' Z, (Q.family j : Set X) ⊆ f '' Metric.ball z δ := by
  classical
  let A := f ⁻¹' Z
  have aux (z : A) : ∃ (i : P.index) (K : Set M), IsCompact K ∧ z.val ∈ interior K ∧
      K ⊆ f ⁻¹' (P.family i : Set X) ∩ Metric.ball z.val δ := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (P.covers z.property)
    obtain ⟨K,hk,hk',he⟩ := exists_compact_between (isCompact_singleton (x := z.val))
      (((P.family i).isOpen.preimage hf.continuous).inter Metric.isOpen_ball)
      (Set.singleton_subset_iff.mpr ⟨hi,Metric.mem_ball_self hd⟩)
    exact ⟨i,K,hk,hk' rfl,he⟩
  choose i K hk hx he using aux
  let D : A → Set X := fun z ↦ f '' interior (K z)
  have ho (z : A) : IsOpen (D z) := hf.isOpenMap _ isOpen_interior
  have hc : Z ⊆ ⋃ z, D z := by
    intro x hz
    obtain ⟨y,rfl⟩ := hs hz
    exact Set.mem_iUnion.mpr ⟨⟨y,hz⟩,y,hx ⟨y,hz⟩,rfl⟩
  obtain ⟨T,hT⟩ := hZ.elim_finite_subcover D ho hc
  let B : T → Opens X := fun z ↦ ⟨D z.val,ho z.val⟩
  have hb : Z ⊆ (iSup B : Opens X) := by
    intro x hz
    obtain ⟨z,hz',hx'⟩ := Set.mem_iUnion₂.mp (hT hz)
    exact Opens.mem_iSup.mpr ⟨⟨z,hz'⟩,hx'⟩
  obtain ⟨J,hJ,U,hu,⟨r⟩,hl⟩ := h B hb
  let Q : Stage Z F := ⟨J,hJ,U,hu,hl⟩
  let z : J → A := fun j ↦ (r.index j).val
  have h1 (j : J) : (U j : Set X) ⊆ f '' K (z j) :=
    fun _ hU ↦ Set.image_mono interior_subset (r.le j hU)
  have h2 (j : J) : f '' K (z j) ⊆ (P.family (i (z j)) : Set X) := by
    rintro _ ⟨x,hx',rfl⟩
    exact (he (z j) hx').1
  let s : Refinement P.family U := ⟨i ∘ z,fun j ↦ (h1 j).trans (h2 j)⟩
  refine ⟨Q,⟨s,K ∘ z,fun j ↦ ⟨hk _,h1 j,h2 j⟩⟩,?_⟩
  intro j
  exact ⟨(z j).val,(z j).property,(h1 j).trans (Set.image_mono
    (fun _ hz ↦ (he (z j) hz).2))⟩

theorem local_sequence [LocallyCompactSpace M] (hf : Topology.IsOpenEmbedding f)
    (hs : Z ⊆ Set.range f) (hZ : IsCompact Z) (h : definition_3_111 Z F) :
    ∃ P : ℕ → Stage Z F, (∀ m, SmallerInside f (P (m+1)) (P m)) ∧ CoverCofinal P := by
  classical
  choose g hg hg' using fun (m : ℕ) (P : Stage Z F) ↦
    local_step hf hs hZ h P (1 / ((m:ℝ)+1)) (by positivity)
  let P : ℕ → Stage Z F := Nat.rec (start h).some g
  refine ⟨P,fun m ↦ hg m (P m),?_⟩
  intro I B hb
  have hZ' : IsCompact (f ⁻¹' Z) := by
    rw [hf.isEmbedding.isCompact_iff,Set.image_preimage_eq_of_subset hs]
    exact hZ
  have hc : f ⁻¹' Z ⊆ ⋃ i, f ⁻¹' (B i : Set X) := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hb hx)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨δ,hd,he⟩ := lebesgue_number_lemma_of_metric hZ'
    (fun i ↦ (B i).isOpen.preimage hf.continuous) hc
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  have aux (j : (P (m+1)).index) : ∃ i, (P (m+1)).family j ≤ B i := by
    obtain ⟨z,hz,hj⟩ := hg' m (P m) j
    obtain ⟨i,hi⟩ := he z hz
    refine ⟨i,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hj hx
    exact hi (Metric.ball_subset_ball hm.le hy)
  choose ρ hρ using aux
  exact ⟨m+1,⟨⟨ρ,hρ⟩⟩⟩

end Metric

theorem sequence_in_open (W : Opens X) [MetrizableSpace W] [LocallyCompactSpace W]
    (hw : Z ⊆ (W : Set X)) (hZ : IsCompact Z) (h : definition_3_111 Z F) :
    ∃ P : ℕ → Stage Z F,
      (∀ m, SmallerInside (Subtype.val : W → X) (P (m+1)) (P m)) ∧ CoverCofinal P := by
  let : MetricSpace W := TopologicalSpace.metrizableSpaceMetric W
  exact local_sequence W.isOpen.isOpenEmbedding_subtypeVal
    (fun x hx ↦ ⟨⟨x,hw hx⟩,rfl⟩) hZ h

theorem remark_3_118_local [T2Space X] (W : Opens X) [MetrizableSpace W] [LocallyCompactSpace W]
    (hw : Z ⊆ (W : Set X)) (hZ : IsCompact Z) (h : definition_3_111 Z F) :
    ∃ P : ℕ → Stage Z F, (∀ m, Smaller (P (m+1)) (P m)) ∧ CoverCofinal P := by
  obtain ⟨P,hp,hc⟩ := sequence_in_open W hw hZ h
  exact ⟨P,fun m ↦ (hp m).smaller continuous_subtypeVal,hc⟩

end ANNS.ChapterII.OrderedCech.Comparison.Along
