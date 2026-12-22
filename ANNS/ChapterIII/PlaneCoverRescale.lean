module

public import ANNS.ChapterIII.CurveCoverTransport
public import ANNS.ChapterIII.CurveFullPeriods

/-! # ANNS III.2, p. 515. Rescaling the uniformizing coordinate. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

def scale (hu : u ≠ 0) : line.Biholo line where
  e := ⟨fun z => u*z,fun z => z/u,fun _ => mul_div_cancel_left₀ _ hu,
    fun x => by change u*(x/u) = x; rw [← mul_div_assoc,mul_div_cancel_left₀ _ hu]⟩
  hol _ := line_iff.mpr (line_good.mpr (analyticAt_const.mul analyticAt_id))
  inv _ := line_iff.mpr (line_good.mpr analyticAt_id.div_const)

variable (hp : IsCoveringMap p) (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line)

include ha in
theorem rescale (hu : u ≠ 0) :
    ∃ hq : IsCoveringMap (fun z => p (u*z)),Lift.LocalBiholo A hq.isLocalHomeomorph line := by
  have h := Lift.unique A hp.isLocalHomeomorph ha
  let e : line.Biholo (Lift.atlas A hp.isLocalHomeomorph) :=
    ⟨(scale hu).e,h.1.comp (scale hu).hol,(scale hu).inv.comp h.2⟩
  have he : (fun z => p (u*z)) = p ∘ e.toHomeomorph := by rfl
  rw [he]
  exact ⟨hp.comp_homeomorph e.toHomeomorph,change_source hp e⟩

theorem compact_of_periods (h : PeriodicCover p)
    (hl : Submodule.span ℝ (h.periods : Set ℂ) = ⊤) : CompactSpace X := by
  let _ : DiscreteTopology h.lattice := h.discrete
  let _ : IsZLattice ℝ h.lattice := ⟨hl⟩
  have hc := IsZLattice.isCompact_range_of_periodic h.lattice p h.quotient.continuous
    (fun z _ hw => (h.translate hw z).trans (by rw [add_zero]))
  rw [h.quotient.surjective.range_eq] at hc
  exact ⟨hc⟩

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
