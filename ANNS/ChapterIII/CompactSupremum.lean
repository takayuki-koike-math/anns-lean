module

public import ANNS.ChapterIII.LocallyBoundedSup

/-! # ANNS III.2.86. A compact parameter may be maximized in an upper semicontinuous function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Envelope

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
  {W : Set X} {g h : X → WithBot ℝ} {b : WithBot ℝ} {ι : Type*} {F : ι → X → WithBot ℝ}

variable {K : Set Y} {f : X × Y → WithBot ℝ}

def peak (K : Set Y) (f : X × Y → WithBot ℝ) (x : X) :=
  sSup ((fun y ↦ f (x,y)) '' K)

theorem attain (hk : IsCompact K) (hne : K.Nonempty)
    (hf : ∀ y ∈ K,UpperSemicontinuousAt f (x,y)) :
    ∃ y ∈ K, peak K f x = f (x,y) ∧ ∀ z ∈ K, f (x,z) ≤ peak K f x := by
  have h : UpperSemicontinuousOn (fun y ↦ f (x,y)) K :=
    fun y hy ↦ ((hf y hy).comp (continuous_const.prodMk continuous_id).continuousAt
      (g := fun z ↦ (x,z))).upperSemicontinuousWithinAt K
  obtain ⟨y,hy,hm⟩ := h.exists_isMaxOn hne hk
  have hg : IsGreatest ((fun y ↦ f (x,y)) '' K) (f (x,y)) :=
    ⟨mem_image_of_mem _ hy,forall_mem_image.mpr fun _ hz ↦ hm hz⟩
  exact ⟨y,hy,hg.csSup_eq,fun _ hz ↦ (hm hz).trans_eq hg.csSup_eq.symm⟩

theorem peak_upper (hk : IsCompact K) (hne : K.Nonempty)
    (hf : ∀ x ∈ W,∀ y ∈ K,UpperSemicontinuousAt f (x,y)) :
    UpperSemicontinuousOn (peak K f) W := by
  intro x hx b hb
  let S := {p : X × Y | f p < b}
  have h : {x} ×ˢ K ⊆ interior S := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    change z = x at hz
    subst z
    obtain ⟨_,_,_,hm⟩ := attain hk hne (hf x hx)
    exact mem_interior_iff_mem_nhds.mpr (hf x hx y hy b ((hm _ hy).trans_lt hb))
  obtain ⟨A,B,ho,_,ha,hb',he⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (ha (mem_singleton x))),
    self_mem_nhdsWithin] with z hz hw
  obtain ⟨y,hy,hg,_⟩ := attain hk hne (hf z hw)
  rw [hg]
  exact interior_subset (s := S) (he (a := (z,y)) ⟨hz,hb' hy⟩)

end ANNS.ChapterIII.Plurisubharmonic.Envelope
