module

public import Oka.NormalizeAxesSplit

/-! The marked finite projection has one fibre consisting of two distinct points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]

namespace TwoAxes

theorem preimages (p : Crossing.axes E F) (z : Fiber (projection E F) p) :
    left E F p.val.1 = z.val ∨ right E F p.val.2 = z.val := by
  have e : z.val.val.1 = p.val := congrArg Subtype.val (show forgetMark E F z.val = p from z.property)
  rw [← e]
  exact split_cases E F z.val

theorem finite (p : Crossing.axes E F) : (Fiber (projection E F) p).Finite := by
  apply (Set.finite_singleton (right E F p.val.2) |>.insert (left E F p.val.1)).subset
  intro z hz
  exact Or.imp Eq.symm Eq.symm (preimages E F p ⟨z,hz⟩)

theorem finiteOver : FiniteOver (projection E F) where
  finite := finite E F
  closed _ _ e := neighbourhood (proper E F) e

theorem over_origin : Fiber (projection E F) (origin E F) =
    {left E F 0,right E F 0} := by
  ext z
  constructor
  · intro hz
    exact Or.imp Eq.symm Eq.symm (preimages E F (origin E F) ⟨z,hz⟩)
  rintro (e|e)
  · rw [e]; exact rfl
  rw [show z = right E F 0 from e]
  exact rfl

theorem over_count : (Fiber (projection E F) (origin E F)).ncard = 2 := by
  rw [over_origin]
  exact Set.ncard_pair (left_ne_right E F _ _)

theorem only_left (p : Crossing.axes E F) (k : p.val.1 ≠ 0)
    (z : separated E F) (h : projection E F z = p) : left E F p.val.1 = z := by
  rcases preimages E F p ⟨z,h⟩ with e|e
  · exact e
  have i : projection E F (right E F p.val.2) = p := (congrArg (projection E F) e).trans h
  exact (k (congrArg (fun t : Crossing.axes E F => t.val.1) i.symm)).elim

theorem only_right (p : Crossing.axes E F) (k : p.val.2 ≠ 0)
    (z : separated E F) (h : projection E F z = p) : right E F p.val.2 = z := by
  rcases preimages E F p ⟨z,h⟩ with e|e
  · have i : projection E F (left E F p.val.1) = p := (congrArg (projection E F) e).trans h
    exact (k (congrArg (fun t : Crossing.axes E F => t.val.2) i.symm)).elim
  exact e

end TwoAxes
end Oka.Grauert.Normalize
