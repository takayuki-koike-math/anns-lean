module

public import ANNS.ChapterII.RankDescentGauge

/-! # ANNS II.3.103. Equivalence between gauges and isomorphisms, including automorphisms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

namespace Cocycle.Gauge
variable {A B : Cocycle X r}

theorem matrices_injective :
    Function.Injective (matrices (A := A) (B := B)) := by
  intro x y h
  apply Gauge.ext
  funext p
  exact Units.ext (congrArg (fun a ↦ a.localMatrix p) h)

end Cocycle.Gauge

namespace Frames
variable (b : Frames M r) (d : Frames N r)

theorem gauge_ofGauge (u : b.transition.Gauge d.transition) : b.gauge d (b.ofGauge d u) = u := by
  apply Cocycle.Gauge.matrices_injective
  rw [gauge_hom]
  exact b.matrices_assemble d _

theorem ofGauge_gauge (u : M ≅ N) : b.ofGauge d (b.gauge d u) = u := by
  apply Iso.ext
  exact b.assemble_matrices d u.hom

def gaugeEquiv : (M ≅ N) ≃ b.transition.Gauge d.transition where
  toFun := b.gauge d
  invFun := b.ofGauge d
  left_inv := b.ofGauge_gauge d
  right_inv := b.gauge_ofGauge d

end Frames

namespace Cocycle
variable (A B : Cocycle X r)

def isoEquiv : (A.moduleSheaf ≅ B.moduleSheaf) ≃ A.Gauge B := by
  have e := A.frames.gaugeEquiv B.frames
  rw [recovers,recovers] at e
  exact e

theorem iso_iff : Nonempty (A.moduleSheaf ≅ B.moduleSheaf) ↔ Nonempty (A.Gauge B) :=
  (A.isoEquiv B).nonempty_congr

end Cocycle

end ANNS.ChapterII.Ringed.RankDescent
