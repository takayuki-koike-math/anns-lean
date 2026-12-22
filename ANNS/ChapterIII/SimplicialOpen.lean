module

public import ANNS.ChapterIII.LimitPanels
public import ANNS.ChapterIII.FiniteProductCells

/-! # Triangulations on arbitrary open subspaces, subordinate to any prescribed cover -/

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

open Nested CWBridge Descent

variable {T U : Triangulation X X} {x y : X} {s t r : Finset X} {G : Set (Set X)}
    {σ τ : Finset (Finset X)} {w z : Finset X → ℝ}

variable [Nonempty X] {L : ℕ → Triangulation X X} {m n : ℕ}

namespace LimitPanels

variable {V : Set X} (hv : ⋃₀ G ⊆ V) (ho : ∀ x ∈ V, ∃ O ∈ G, O ∈ 𝓝 x)


include hv ho in
theorem assemble [T2Space X] (h : Stages L G) :
    ∃ U : Triangulation V X,
      (∀ {x y : V}, Shared U x y → ∃ n, Shared (L n) x.val y.val) ∧
      ∀ s ∈ U.complex.faces, ∃ O ∈ G, ∀ x ∈ patch U s, x.val ∈ O := by
  let A : Family L G → Type := fun p => ↥(closedFace p.val)
  let _ : ∀ p, CompactSpace (A p) :=
    fun p => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace p.val)
  have he (p q : Family L G) (z : A p) (w : A q) : point hv p z = point hv q w ↔ z.val = w.val := by
    let m := max (index p) (index q)
    have hf := later hv h p z (n := m) (le_max_left ..)
    have hg := later hv h q w (n := m) (le_max_right ..)
    constructor
    · intro e
      rw [← hf,← hg,e]
    exact fun e => Subtype.ext ((L m).homeomorph.injective (Subtype.ext (hf.trans (e.trans hg.symm))))
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := A) (fun p => p.val)
    (fun _ => Subtype.val) (fun _ => continuous_subtypeVal) (fun _ => Subtype.range_coe)
    (point hv) (continuous_point hv) (locally_finite hv ho h) (covers hv ho h) he
  refine ⟨U,?_,?_⟩
  · rintro x y ⟨s,hx,hy⟩
    obtain ⟨p,z,rfl⟩ := covers hv ho h x
    obtain ⟨q,w,rfl⟩ := covers hv ho h y
    rw [hu] at hx hy
    refine ⟨max (index p) (index q),s,?_,?_⟩
    · rw [later hv h p z (le_max_left ..)]
      exact hx
    rw [later hv h q w (le_max_right ..)]
    exact hy
  intro s hs
  let y : realization U.complex := ⟨_,s,hs,barycenter_mem _ (U.complex.isRelLowerSet_faces hs).1⟩
  let : Nonempty V := ⟨U.homeomorph.symm y⟩
  obtain ⟨x,hx⟩ := exists_interior hs
  obtain ⟨p,z,rfl⟩ := covers hv ho h x
  rw [hu] at hx
  obtain ⟨O,hO,hh⟩ := (fixed p).small
  refine ⟨O,hO,?_⟩
  intro y hy
  let z' : closedFace p.val := ⟨_,closedFace_mono (hx.mono z.property) hy⟩
  have e : point hv p z' = y := U.homeomorph.injective (Subtype.ext (hu p z'))
  rw [← e]
  apply hh
  change ((L (index p)).homeomorph _).val ∈ closedFace p.val
  rw [value]
  exact z'.property

end LimitPanels
end Adaptive

open Adaptive ComplexGeometry.AnalyticGeometry CWBridge

variable [T2Space X] {V : Set X}

/-- The new closed simplices lie in the prescribed sets. All old open
simplex tests remain constant on each new open simplex. -/
theorem subordinate_open (T : Triangulation X ι) {G : Set (Set X)}
    (hv : ⋃₀ G ⊆ V) (ho : ∀ x ∈ V, ∃ O ∈ G, O ∈ 𝓝 x) :
    ∃ κ : Type, ∃ U : Triangulation V κ,
      (∀ {x y : V}, Shared U x y → Shared T x.val y.val) ∧
      ∀ s ∈ U.complex.faces, ∃ O ∈ G, ∀ x ∈ patch U s, x.val ∈ O := by
  rcases isEmpty_or_nonempty X with h|h
  · obtain ⟨κ,⟨U⟩⟩ := singleton_space V
    refine ⟨κ,U,fun {x} => isEmptyElim x.val,?_⟩
    intro s hs
    let y : realization U.complex := ⟨_,s,hs,barycenter_mem _ (U.complex.isRelLowerSet_faces hs).1⟩
    exact isEmptyElim (U.homeomorph.symm y).val
  obtain ⟨L,hl,he⟩ := exists_stages T G
  obtain ⟨U,hu,hs⟩ := LimitPanels.assemble hv ho hl
  exact ⟨_,U,fun h => (hu h).elim fun n h => he n h,hs⟩

theorem open_cells (T : Triangulation X ι) (hv : IsOpen V) :
    ∃ κ : Type, ∃ U : Triangulation V κ,
      ∀ {x y : V}, Shared U x y → Shared T x.val y.val := by
  obtain ⟨κ,U,hu,_⟩ := subordinate_open T (G := {V}) (V := V)
    (by simp) (fun _ hx => ⟨V,mem_singleton V,hv.mem_nhds hx⟩)
  exact ⟨κ,U,hu⟩

theorem triangulable_open (h : Triangulable X) (hv : IsOpen V) : Triangulable V := by
  obtain ⟨_,⟨T⟩⟩ := h
  obtain ⟨κ,U,_⟩ := open_cells T hv
  exact ⟨κ,⟨U⟩⟩

end ANNS.ChapterIII.Triangulations
