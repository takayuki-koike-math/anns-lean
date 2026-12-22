module

public import ANNS.ChapterIII.AffineExpansion
public import ANNS.ChapterIII.AffineUnique

/-! # A locally finite triangulation respecting every sign test -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walls

variable {A : Walls E J} {x y z : E} {i j : J} {p q : A.Label}

variable {s t : Finset A.Label} {w z : A.Label → ℝ}


def Panels (A : Walls E J) := {s : Finset A.Label | s.Nonempty ∧ Chain s}

def top (p : A.Panels) : A.Label :=
  (p.property.2.top p.property.1).choose

theorem below_top (p : A.Panels) : ∀ q ∈ p.val, q ≤ top p :=
  (p.property.2.top p.property.1).choose_spec.2

def point (p : A.Panels) (z : closedFace p.val) := value p.val z.val

theorem Regular.locally_finite_panels (h : A.Regular) :
    LocallyFinite (fun p : A.Panels => range (point p)) := by
  intro x
  obtain ⟨V,hv,hf⟩ := h.locally_finite x
  have hg := hf.biUnion (t := fun q => ((h.below q).toFinset.powerset : Set (Finset A.Label)))
    (fun _ _ => Finset.finite_toSet _)
  refine ⟨V,hv,(hg.preimage (f := fun p : A.Panels => p.val) Subtype.val_injective.injOn).subset ?_⟩
  rintro p ⟨_,⟨z,rfl⟩,hz⟩
  exact mem_iUnion₂.mpr ⟨top p,⟨_,cell_value z.property (below_top p),hz⟩,
    Finset.mem_powerset.mpr (fun _ hm => (h.below _).mem_toFinset.mpr (below_top p _ hm))⟩

theorem Regular.covers (h : A.Regular) (x : E) : ∃ p z, point (A := A) p z = x := by
  obtain ⟨s,w,hc,_,hw,he⟩ := h.expansion x
  exact ⟨⟨s,hw.nonempty,hc⟩,⟨w,hw.1⟩,he⟩

def Fits (A : Walls E J) (T : Triangulation E A.Label) : Prop :=
  ∀ x s, Carried (T.homeomorph x).val s → Chain s ∧ value s (T.homeomorph x).val = x

theorem Regular.triangulate (h : A.Regular) :
    ∃ T : Triangulation E A.Label, A.Fits T := by
  let D : A.Panels → Type := fun p => ↥(closedFace p.val)
  let _ : ∀ p, CompactSpace (D p) :=
    fun p => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace p.val)
  have he (p q : A.Panels) (z : D p) (w : D q) : point p z = point q w ↔ z.val = w.val := by
    refine ⟨unique p.property.2 q.property.2 z.property w.property,?_⟩
    intro e
    obtain ⟨s,hs,hz⟩ := carrier_exists z.property
    have hw : Carried w.val s := e ▸ hz
    unfold point
    rw [← value_subset hs hz.1.2.1,← value_subset (hw.mono w.property) hw.1.2.1,e]
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := D) (fun p => p.val)
    (fun _ => Subtype.val) (fun _ => continuous_subtypeVal) (fun _ => Subtype.range_coe)
    point (fun _ => (continuous_value _).comp continuous_subtypeVal)
    h.locally_finite_panels h.covers he
  refine ⟨U,?_⟩
  intro x s hx
  obtain ⟨p,w,rfl⟩ := h.covers x
  rw [hu] at hx ⊢
  exact ⟨p.property.2.mono (hx.mono w.property),value_subset (hx.mono w.property) hx.1.2.1⟩

theorem Fits.shared {T : Triangulation E A.Label} (h : A.Fits T) (he : Shared T x y) :
    A.code x = A.code y := by
  obtain ⟨s,hx,hy⟩ := he
  obtain ⟨hc,ha⟩ := h _ _ hx
  obtain ⟨_,hb⟩ := h _ _ hy
  obtain ⟨q,hq,hl⟩ := hc.top hx.nonempty
  rw [← ha,← hb,code_value hx hq hl,code_value hy hq hl]

theorem Regular.open_cells (h : A.Regular) {V : Set E} (hv : IsOpen V) :
    ∃ κ : Type, ∃ T : Triangulation V κ,
      ∀ {x y : V}, Shared T x y → A.code x.val = A.code y.val := by
  obtain ⟨U,hu⟩ := h.triangulate
  obtain ⟨κ,T,ht⟩ := Triangulations.open_cells U hv
  exact ⟨κ,T,fun he => hu.shared (ht he)⟩

end Walls
end ANNS.ChapterIII.Triangulations
