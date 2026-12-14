module

public import ANNS.ChapterI.LineSlabs
public import Mathlib.Topology.Algebra.Group.Units

/-! # A section along each family of short paths and its transition ratios
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open unitInterval CousinData
variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cocycle ι X ℂˣ} {F : Y → X} {V W : Set Y} {u v : ι → Y → ℂˣ}
variable {H : I × Y → X} {x : X}

/-- Along a contracting homotopy, every parameter has an open
neighborhood admitting a section over the entire time interval. -/
theorem local_frame (c : Cocycle ι X ℂˣ) (hH : Continuous H) (hx : ∀ y,H (0,y) = x)
    (j : ι) (hj : x ∈ c.U j) (y : Y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∃ s,Frame c H (univ ×ˢ V) s ∧
      ∀ i z,s i (0,z) = c.transition i j x := by
  let P := fun t : I ↦ ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∃ s,Frame c H (slab V t) s ∧
      ∀ i z,s i (0,z) = c.transition i j x
  suffices h : P 1 by
    obtain ⟨V,ho,hy,s,hs,e⟩ := h
    exact ⟨V,ho,hy,s,hs.mono (fun p h ↦ ⟨le_one _,h.2⟩),e⟩
  refine AlgebraicTopology.Cell.cut_induction
    (S := fun i ↦ (fun t ↦ H (t,y)) ⁻¹' c.U i)
    (fun i ↦ (c.isOpen_U i).preimage (hH.comp (continuous_id.prodMk continuous_const)))
    (fun t ↦ c.cover (H (t,y))) P ?_ ?_
  · refine ⟨univ,isOpen_univ,trivial,fun i _ ↦ c.transition i j x,?_,fun _ _ ↦ rfl⟩
    refine ⟨fun _ ↦ continuousOn_const,?_⟩
    rintro i k ⟨t,z⟩ h hi hk
    obtain rfl : t = 0 := (show t ≤ 0 from h.1).antisymm zero_le
    rw [hx] at hi hk ⊢
    exact (c.cocycle _ _ _ _ hi hk hj).symm
  · rintro a b hab i hi ⟨V,ho,hy,s,hs,e⟩
    obtain ⟨W,Z,_,hZ,hw,hz,ht⟩ := generalized_tube_lemma (isCompact_Icc (a := a) (b := b))
      (isCompact_singleton (x := y)) ((c.isOpen_U i).preimage hH)
      (by rintro ⟨t,z⟩ ⟨h,(rfl : z=y)⟩;exact hi h)
    obtain ⟨v,hv,he⟩ := extend_slab hH
      (hs.mono (W := slab (V ∩ Z) a) (fun _ h ↦ ⟨h.1,h.2.1⟩)) hab i
        (fun p hp ↦ ht ⟨hw hp.1,hp.2.2⟩)
    exact ⟨V ∩ Z,ho.inter hZ,⟨hy,hz (mem_singleton _)⟩,v,hv,
      fun i z ↦ (he i z).trans (e i z)⟩

/-- The quotient of two coordinates is independent of the chart. -/
def ratio (c : Cocycle ι X ℂˣ) (F : Y → X) (u v : ι → Y → ℂˣ) (y : Y) :=
  u (c.cover (F y)).choose y / v (c.cover (F y)).choose y

theorem ratio_eq (hu : Frame c F V u) (hv : Frame c F W v)
    {y : Y} (hy : y ∈ V) (hz : y ∈ W) {i : ι} (hi : F y ∈ c.U i) :
    ratio c F u v y = u i y / v i y := by
  unfold ratio
  rw [hu.compat _ i y hy (c.cover (F y)).choose_spec hi,
    hv.compat _ i y hz (c.cover (F y)).choose_spec hi,mul_div_mul_left_eq_div]

theorem ratio_cont (hF : Continuous F) (hu : Frame c F V u) (hv : Frame c F W v) :
    ContinuousOn (ratio c F u v) (V ∩ W) := by
  intro y hy
  obtain ⟨i,hi⟩ := c.cover (F y)
  have hn : F ⁻¹' c.U i ∈ 𝓝 y := (c.isOpen_U i).preimage hF |>.mem_nhds hi
  have hc := ((hu.cont i).mono
    (show (V ∩ W) ∩ F ⁻¹' c.U i ⊆ V ∩ F ⁻¹' c.U i from fun _ h ↦ ⟨h.1.1,h.2⟩)).div'
    ((hv.cont i).mono (fun _ h ↦ ⟨h.1.2,h.2⟩))
  have h := hc.congr (g := ratio c F u v)
    (fun z hz ↦ ratio_eq hu hv hz.1.1 hz.1.2 hz.2)
  exact (continuousWithinAt_inter hn).mp (h y ⟨hy,hi⟩)

end ANNS.LineClass
