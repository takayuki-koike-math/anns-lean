module

public import ANNS.ChapterI.MonoNecessary

/-! # Locally constant path frames for the suspension construction
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open AlgebraicTopology Path.Homotopic.Quotient
open scoped unitInterval
variable {X ι : Type*} [TopologicalSpace X] {b x y z : X}

abbrev Paths (x y : X) := Path.Homotopic.Quotient x y
abbrev Loop (b : X) := (Pi1 X b)ᵐᵒᵖ

def frameChange (p q : Paths b x) : Loop b :=
  MulOpposite.op (MulOpposite.op (FundamentalGroup.fromPath (q.trans p.symm)))

theorem frame_mul (p q r : Paths b x) :
    frameChange p q * frameChange q r = frameChange p r := by
  change MulOpposite.op (MulOpposite.op
    (FundamentalGroup.fromPath ((r.trans q.symm).trans (q.trans p.symm)))) = _
  rw [trans_assoc,← trans_assoc q.symm,symm_trans,refl_trans]
  rfl

theorem frame_refl (p : Paths b x) : frameChange p p = 1 := by
  unfold frameChange
  rw [trans_symm]
  rfl

theorem inverse_trans (p : Paths x y) (q : Paths y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  have h : (p.trans q).trans (q.symm.trans p.symm) = Path.Homotopic.Quotient.refl x := by
    rw [trans_assoc,← trans_assoc q,trans_symm,refl_trans,trans_symm]
  rw [← trans_refl (p.trans q).symm,← h,← trans_assoc,symm_trans,refl_trans]

theorem frame_append (p q : Paths b x) (r : Paths x y) :
    frameChange (p.trans r) (q.trans r) = frameChange p q := by
  unfold frameChange
  rw [inverse_trans,trans_assoc,← trans_assoc r,trans_symm,refl_trans]

/-- A local family of paths from b, stable up to homotopy under appending a
path inside a chart. No topology on a universal cover is presupposed. -/
structure PathAtlas (b : X) (ι : Type*) where
  U : ι → Set X
  opened : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  s : ι → ∀ x, Paths b x
  start : ∀ i, b ∈ U i → s i b = Path.Homotopic.Quotient.refl b
  extend : ∀ i {x y} (γ : Path x y), (∀ t,γ t ∈ U i) →
    (s i x).trans (Path.Homotopic.Quotient.mk γ) = s i y

end ANNS.CousinData.Flat
