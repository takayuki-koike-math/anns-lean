module

public import ANNS.ChapterI.EmbeddedBoundaryStokes

/-! # The geometric boundary is intrinsic and closed

An interior parameter cannot be sent to the face. Otherwise the first
coordinate acquires a local minimum and its derivative vanishes, contrary
to the inverse differential on the relative overlap.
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

namespace ANNS.EmbeddedBoundary
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

namespace Patch
variable (P Q : Patch E Y n)

theorem inverse_derivative {x : Model n} (hx : x ∈ P.overlap Q) :
    (fderiv ℝ (Q.change P) (P.change Q x)).comp (fderiv ℝ (P.change Q) x) =
      ContinuousLinearMap.id ℝ _ := by
  have h := ((Q.change_diff P (P.change_maps Q hx)).hasFDerivAt.comp x
    (P.change_diff Q hx).hasFDerivAt).hasFDerivWithinAt (s := P.overlap Q)
  apply (P.unique_overlap Q x hx).eq h
  exact (hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt.congr
    (fun _ hy ↦ P.change_left Q hy) (P.change_left Q hx)

theorem change_pos {x : Model n} (hx : x ∈ P.overlap Q) (hp : 0 < x 0) :
    0 < P.change Q x 0 := by
  have hy := P.change_maps Q hx
  have h : 0 ≤ P.change Q x 0 := hy.1.2
  obtain h|h := h.eq_or_lt
  · exfalso
    let L : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hm : IsLocalMin (L ∘ P.change Q) x := by
      filter_upwards [(P.overlap_open Q).mem_nhds ⟨hx.1.1,hx.2⟩,
        (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hp] with z hz hz'
      change P.change Q x 0 ≤ P.change Q z 0
      rw [← h]
      exact (P.change_maps Q (x := z) ⟨⟨hz.1,le_of_lt hz'⟩,hz.2⟩).1.2
    have hzero := hm.hasFDerivAt_eq_zero
      (L.hasFDerivAt.comp x (P.change_diff Q hx).hasFDerivAt)
    have hi := Q.inverse_derivative P hy
    rw [P.change_left Q hx] at hi
    have he : L=0 := by
      calc
        _ = L.comp ((fderiv ℝ (P.change Q) x).comp
            (fderiv ℝ (Q.change P) (P.change Q x))) := by rw [hi]; rfl
        _ = (L.comp (fderiv ℝ (P.change Q) x)).comp
            (fderiv ℝ (Q.change P) (P.change Q x)) := rfl
        _ = 0 := by rw [hzero]; rfl
    have hn : (1 : ℝ)=0 := congrArg (fun f : Model n →L[ℝ] ℝ ↦ f (fun _ ↦ 1)) he
    exact one_ne_zero hn
  · exact h

theorem change_face {x : Model n} (hx : x ∈ P.overlap Q) (hz : x 0=0) :
    P.change Q x 0=0 := by
  refine le_antisymm (le_of_not_gt ?_) (P.change_maps Q hx).1.2
  intro h
  have hp := Q.change_pos P (P.change_maps Q hx) h
  rw [P.change_left Q hx,hz] at hp
  exact lt_irrefl _ hp

end Patch

namespace Atlas
variable {ι κ : Type*} (B : Atlas E Y n ι) (D : Atlas E Y n κ)

theorem mem_boundary {x : M} (i : ι) (hx : x ∈ Y ∩ B.patches i) :
    x ∈ B.boundary ↔ (B.patch i).coord x 0=0 := by
  constructor
  · rintro ⟨j,z,hz,rfl⟩
    exact (B.patch j).change_face (B.patch i) ⟨(B.patch j).face_mem hz,hx.2⟩
      (Fin.insertNth_apply_same _ _ _)
  · intro h
    let z := (0 : Fin (n+1)).removeNth (α := fun _ ↦ ℝ) ((B.patch i).coord x)
    have he : Patch.face z=(B.patch i).coord x := by
      have he' := (0 : Fin (n+1)).insertNth_self_removeNth ((B.patch i).coord x)
      rw [h] at he'
      exact he'
    exact ⟨i,z,he.symm ▸ ((B.patch i).inverse_maps hx).1,
      (congrArg (B.patch i).param he).trans ((B.patch i).param_coord hx)⟩

theorem boundary_mono : B.boundary ⊆ D.boundary := by
  rintro _ ⟨i,z,hz,rfl⟩
  obtain ⟨j,hj⟩ := D.covers ((B.patch i).param (Patch.face z))
  apply (D.mem_boundary j ⟨((B.patch i).maps ((B.patch i).face_mem hz)).1,hj⟩).mpr
  exact (B.patch i).change_face (D.patch j) ⟨(B.patch i).face_mem hz,hj⟩
    (Fin.insertNth_apply_same _ _ _)

theorem boundary_eq : B.boundary = D.boundary :=
  Subset.antisymm (B.boundary_mono D) (D.boundary_mono B)

theorem boundary_closed : IsClosed B.boundary := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases hy : x ∈ Y
  · obtain ⟨i,hi⟩ := B.covers x
    have hn := mt (B.mem_boundary i ⟨hy,hi⟩).mpr hx
    have hc := (continuous_apply (0 : Fin (n+1))).continuousAt.comp
      ((B.patch i).inverse_smooth.continuousOn.continuousAt
        ((B.patch i).open_ambient.mem_nhds hi))
    filter_upwards [(B.patch i).open_ambient.mem_nhds hi,
      hc.preimage_mem_nhds (isOpen_ne.mem_nhds hn)] with y hj hne
    exact fun h ↦ hne ((B.mem_boundary i ⟨B.boundary_subset h,hj⟩).mp h)
  · exact mem_of_superset (B.closed.isOpen_compl.mem_nhds hy) (compl_subset_compl.mpr B.boundary_subset)

end Atlas

end ANNS.EmbeddedBoundary
