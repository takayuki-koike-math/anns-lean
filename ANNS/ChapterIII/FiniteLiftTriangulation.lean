module

public import ANNS.ChapterIII.FiniteLiftPanels

/-! # Triangulating a finite proper map over a triangulated base

Only the restrictions over open faces are covering maps. In particular
the number of sheets can change across faces. All inverse images of
subcomplexes, and all closed sets constant on the sheets, are respected.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations
namespace FiniteLift
open CWBridge

variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation Y ι} {p : X → Y}

open Nested GraphWeights

/-- Points upstairs lie on one continuous section of one open face downstairs. -/
def SameSheet (p : X → Y) (T : Triangulation Y ι) (x z : X) : Prop :=
  ∃ s ∈ T.complex.faces, p x ∈ stratum T s ∧ p z ∈ stratum T s ∧
    ∃ g : Y → X, SectionOn p (stratum T s) g ∧ g (p x) = x ∧ g (p z) = z

theorem SameSheet.shared {x z : X} (h : SameSheet p T x z) : Shared T (p x) (p z) := by
  obtain ⟨s,_,hx,hz,_⟩ := h
  exact ⟨s,hx,hz⟩

variable [T2Space X] [T2Space Y]

theorem same_sheet_of_labels (h : OverFaces p T) {a b : Panel p T}
    {w : Domain a} {z : Domain b} {σ τ : Finset (Finset ι)}
    (hw : Carried w.val σ) (hz : Carried z.val τ)
    (he : σ.map (graph (tag a)) = τ.map (graph (tag b))) :
    SameSheet p T (liftPoint a w) (liftPoint b z) := by
  obtain rfl := match_support he
  obtain ⟨s,hs,hl⟩ := (a.1.property.2.1.mono (hw.mono w.property)).top hw.nonempty
  have ha := hw.mono w.property hs
  have hm := align h hw hz hs hl (match_vertex he hs).2
  unfold SameSheet
  rw [project a w,project b z]
  exact ⟨s,a.1.property.2.2 s ha,carrier_top a hw hs hl,carrier_top b hz hs hl,
    a.2.val,(section_sub a ha).mono (fun _ hy => hy.1),rfl,hm.symm⟩

/-- The complex is locally finite even when the base has infinitely many
simplices and the sizes of the fibers have no global bound. -/
theorem triangulation (hp : IsProperMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (h : OverFaces p T) :
    ∃ U : Triangulation X (Finset ι × X), ∀ {x z}, Shared U x z → SameSheet p T x z := by
  let : ∀ a : Panel p T, CompactSpace (Domain a) :=
    fun a => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace a.1.val)
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := fun a : Panel p T => Domain a)
    (fun a => a.1.val.map (graph (tag a)))
    (fun a w => push (tag a) w.val) (fun a => (continuous_push _).comp continuous_subtypeVal)
    (fun a => push_range _ _) (fun a => liftPoint a) (fun a => continuous_lift a)
    (lift_locally_finite hp hf h) (lift_cover hp hf h)
    (fun _ _ _ _ => ⟨push_lift h,pull_lift h⟩)
  refine ⟨U,?_⟩
  rintro x y ⟨u,hx,hy⟩
  obtain ⟨a,w,rfl⟩ := lift_cover hp hf h x
  obtain ⟨b,z,rfl⟩ := lift_cover hp hf h y
  rw [hu] at hx hy
  obtain ⟨σ,_,hw⟩ := carrier_exists w.property
  obtain ⟨τ,_,hz⟩ := carrier_exists z.property
  exact same_sheet_of_labels h hw hz
    (((push_carried _ hw).unique hx).trans (hy.unique (push_carried _ hz)))

/-- All closed sheetwise conditions can be imposed simultaneously. -/
theorem sheet_cells (hp : IsProperMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (h : OverFaces p T) :
    ∃ U : Triangulation X (Finset ι × X), ∀ A : Set X, IsClosed A →
      (∀ {x z}, SameSheet p T x z → x ∈ A → z ∈ A) → OnFaces U A := by
  obtain ⟨U,hu⟩ := triangulation hp hf h
  exact ⟨U,fun _ hc ha => ⟨hc,fun he => ha (hu he)⟩⟩

theorem pullback_cells (hp : IsProperMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (h : OverFaces p T) :
    ∃ U : Triangulation X (Finset ι × X), ∀ A, OnFaces T A → OnFaces U (p ⁻¹' A) := by
  obtain ⟨U,hu⟩ := sheet_cells hp hf h
  exact ⟨U,fun A ha => hu _ (ha.closed.preimage hp.continuous) (fun he => ha.shared he.shared)⟩

end FiniteLift
end ANNS.ChapterIII.Triangulations
