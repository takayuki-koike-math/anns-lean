module

public import ANNS.ChapterI.IntegralSmallSingularOpenCover
public import ANNS.ChapterI.IntegralFirstQuadrantSingles
public import ANNS.ChapterI.IntegralFirstQuadrantMaps

/-! # ANNS II.3.81–84. The union edge represented by a single term. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
variable {ι : Type} {X : SSet.{0}} (U : ι → X.Subcomplex)

abbrev Terms (p q : ℕ) := Cochain U ℂ q p
abbrev Total (m : ℕ) := (signedDiagram U ℂ).total.Cohomology (signedDiagram U ℂ).d_square m
abbrev TC (m : ℕ) := (signedDiagram U ℂ).total.cycles m
abbrev cls (m : ℕ) := (signedDiagram U ℂ).total.classOf (signedDiagram U ℂ).d_square m
abbrev SC (X : SSet.{0}) (m : ℕ) :=
  Integral.NonnegativeCohomology.cycles (Integral.SimplicialCochains.differential X ℂ) m
abbrev scClass (X : SSet.{0}) (m : ℕ) :=
  Integral.NonnegativeCohomology.classOf _
    (Integral.SimplicialCochains.differential_square X ℂ) m


def unionCycle (m : ℕ) (z : SC (union U : SSet) m) : TC U m :=
  ⟨single (Terms U) 0 m (augmentation U ℂ m z.val),by
    constructor
    · change _ ∈ diagonal (Terms U) m
      simpa using single_diagonal (Terms U) 0 m (augmentation U ℂ m z.val)
    · change (signedDiagram U ℂ).d (single _ 0 m (augmentation U ℂ m z.val)) = 0
      rw [(signedDiagram U ℂ).d_single]
      change single (Terms U) 1 m (coboundary U ℂ m 0 (augmentation U ℂ m z.val)) +
        single (Terms U) 0 (m+1) ((-1 : ℤ)^0 •
          differential U ℂ m 0 (augmentation U ℂ m z.val)) = 0
      have hz : Integral.SimplicialCochains.differential (union U : SSet) ℂ m z.val = 0 :=
        z.property
      rw [augmentation_closed, ← augmentation_differential, hz,map_zero,
        smul_zero,single_zero,single_zero,add_zero]⟩

theorem union_class (m : ℕ) (z : SC (union U : SSet) m) :
    unionTotalEquiv U ℂ m (scClass _ m z) = cls U m (unionCycle U m z) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact flip_single (fun p q ↦ Cochain U ℂ p q) m 0 (augmentation U ℂ m z.val)

def pull {Y : SSet.{0}} (f : X ⟶ Y) (m : ℕ) (z : SC Y m) : SC X m :=
  ⟨Integral.SimplicialCochains.pullback ℂ f m z.val,by
    change Integral.SimplicialCochains.differential X ℂ m _ = 0
    rw [← Integral.SimplicialCochains.pullback_differential,
      show Integral.SimplicialCochains.differential Y ℂ m z.val = 0 from z.property,map_zero]⟩

theorem pull_class {Y : SSet.{0}} (f : X ⟶ Y) (m : ℕ) (z : SC Y m) :
    Integral.SimplicialCochains.cohomologyPullback ℂ f m (scClass _ m z) =
      scClass _ m (pull f m z) := rfl

end ANNS.ChapterII.CechPeriod
