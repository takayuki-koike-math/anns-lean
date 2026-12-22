module

public import ANNS.ChapterIII.EnvelopeFormula

/-! # ANNS III.2.86. Local uniform upper bounds, pointwise suprema and their least upper semicontinuous majorant. -/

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

def LocallyBounded (W : Set X) (F : ι → X → WithBot ℝ) : Prop :=
  ∀ x ∈ W,∃ M : ℝ,∀ᶠ z in 𝓝 x,∀ i,F i z ≤ M

def supFamily (F : ι → X → WithBot ℝ) (x : X) : WithBot ℝ := ⨆ i, F i x

def envelope (F : ι → X → WithBot ℝ) : X → WithBot ℝ := reg (supFamily F)

theorem LocallyBounded.bound (hb : LocallyBounded W F) (hx : x ∈ W) :
    BddAbove (range fun i ↦ F i x) := by
  obtain ⟨M,hM⟩ := hb _ hx
  exact ⟨M,forall_mem_range.mpr hM.self_of_nhds⟩

theorem LocallyBounded.member (hb : LocallyBounded W F) (hx : x ∈ W) (i : ι) :
    F i x ≤ supFamily F x := le_ciSup (hb.bound hx) i

theorem LocallyBounded.preimage (hb : LocallyBounded W F) {e : Y → X} {V : Set Y}
    (he : ∀ y ∈ V,ContinuousAt e y) (hs : MapsTo e V W) :
    LocallyBounded V (fun i ↦ F i ∘ e) := by
  intro y hy
  obtain ⟨M,hM⟩ := hb _ (hs hy)
  exact ⟨M,(he _ hy).eventually hM⟩

variable [Nonempty ι]

theorem LocallyBounded.sup (hb : LocallyBounded W F) (hx : x ∈ W) :
    BoundedAt (supFamily F) x := by
  obtain ⟨M,hM⟩ := hb _ hx
  exact ⟨M,hM.mono fun _ hz ↦ ciSup_le hz⟩

theorem LocallyBounded.le (hb : LocallyBounded W F) (hx : x ∈ W) (i : ι) :
    F i x ≤ envelope F x := (hb.member hx i).trans (majorizes (hb.sup hx))

theorem LocallyBounded.upper (hb : LocallyBounded W F) :
    UpperSemicontinuousOn (envelope F) W :=
  fun _ hx b h ↦ (upper_at (hb.sup hx) b h).filter_mono nhdsWithin_le_nhds

theorem LocallyBounded.formula (hb : LocallyBounded W F) (hx : x ∈ W) :
    (↑(envelope F x) : WithTop (WithBot ℝ)) = ⨅ V : Set X, ⨅ _ : IsOpen V, ⨅ _ : x ∈ V,
      ⨆ y ∈ V,(↑(supFamily F y) : WithTop (WithBot ℝ)) :=
  open_formula (hb.sup hx)

end ANNS.ChapterIII.Plurisubharmonic.Envelope
