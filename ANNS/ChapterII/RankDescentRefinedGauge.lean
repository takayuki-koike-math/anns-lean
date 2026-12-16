module

public import ANNS.ChapterII.RankDescentRefinement

/-! # ANNS II.3.103. Refined changes of frame and the product-cover gauge relation agree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

namespace Cocycle
variable {A B : Cocycle X r} {ι : Type u} (data : Change A B ι)

namespace Change

def shift (p : ι × ι) : GLr r (data.W p.1 ⊓ data.W p.2) :=
  B.g (data.rgt p.2) (data.rgt p.1) (inf_le_right.trans (data.right _))
    (inf_le_left.trans (data.right _)) * resGL inf_le_left (data.ψ p.1)

theorem shift_law (p q : ι × ι) (h : T ≤ data.W p.1 ⊓ data.W p.2)
    (k : T ≤ data.W q.1 ⊓ data.W q.2) :
    resGL h (data.shift p) * A.g (data.l p.1) (data.l q.1)
      ((h.trans inf_le_left).trans (data.left _)) ((k.trans inf_le_left).trans (data.left _)) =
    B.g (data.rgt p.2) (data.rgt q.2)
      ((h.trans inf_le_right).trans (data.right _)) ((k.trans inf_le_right).trans (data.right _)) *
      resGL k (data.shift q) := by
  rw [shift,shift,map_mul,map_mul,g_res,g_res,resGL_comp,resGL_comp,mul_assoc,
    data.compatible p.1 q.1 (h.trans inf_le_left) (k.trans inf_le_left),
    ← mul_assoc,g_mul,← mul_assoc (B.g (data.rgt p.2) (data.rgt q.2)
      ((h.trans inf_le_right).trans (data.right _)) ((k.trans inf_le_right).trans (data.right _))),
    g_mul]

def gauge : data.source.transition.Gauge data.target.transition where
  ψ p := data.shift p
  commute p q _ h k := by
    have he := data.shift_law p q h k
    rw [← data.source_g p.1 q.1 (h.trans inf_le_left) (k.trans inf_le_left),
      ← data.target_g p.2 q.2 (h.trans inf_le_right) (k.trans inf_le_right)] at he
    exact he

def iso : A.moduleSheaf ≅ B.moduleSheaf := data.source.ofGauge data.target data.gauge

def direct : A.Gauge B := A.isoEquiv B data.iso

include data in
theorem class_eq : ofCocycle A = ofCocycle B :=
  (cocycle_eq A B).mpr ⟨data.direct⟩

end Change

def Gauge.change (u : A.Gauge B) : Change A B (A.I × B.I) where
  W := A.common B
  cover := A.common_cover B
  l := Prod.fst
  rgt := Prod.snd
  left _ := inf_le_left
  right _ := inf_le_right
  ψ := u.ψ
  compatible := u.commute

theorem common_refinement :
    Nonempty (A.Gauge B) ↔ ∃ ι : Type u, Nonempty (Change A B ι) :=
  ⟨fun ⟨w⟩ ↦ ⟨_,⟨w.change⟩⟩,fun ⟨_,⟨data⟩⟩ ↦ ⟨data.direct⟩⟩

end Cocycle

end ANNS.ChapterII.Ringed.RankDescent
