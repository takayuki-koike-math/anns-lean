module

public import ANNS.ChapterI.IntegralSmallSingularOpenCover
public import ANNS.ChapterI.IntegralFirstQuadrantSingles
public import ANNS.ChapterI.IntegralFirstQuadrantMaps

/-! # ANNS II.3.81. Representatives of the union edge with arbitrary abelian coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
variable {ι : Type u} {X : SSet.{u}} (U : ι → X.Subcomplex) (G : Type u) [AddCommGroup G]

abbrev Terms (p q : ℕ) := Cochain U G q p
abbrev Total (m : ℕ) := (signedDiagram U G).total.Cohomology (signedDiagram U G).d_square m
abbrev TC (m : ℕ) := (signedDiagram U G).total.cycles m
abbrev cls (m : ℕ) := (signedDiagram U G).total.classOf (signedDiagram U G).d_square m
variable {G}

abbrev SC (X : SSet.{u}) (m : ℕ) :=
  Integral.NonnegativeCohomology.cycles (Integral.SimplicialCochains.differential X G) m
abbrev scClass (G : Type u) [AddCommGroup G] (X : SSet.{u}) (m : ℕ) :=
  Integral.NonnegativeCohomology.classOf _
    (Integral.SimplicialCochains.differential_square X G) m


variable (G)

def unionCycle (m : ℕ) (z : SC (G := G) (union U : SSet) m) : TC U G m :=
  ⟨single (Terms U G) 0 m (augmentation U G m z.val),by
    constructor
    · change _ ∈ diagonal (Terms U G) m
      simpa using single_diagonal (Terms U G) 0 m (augmentation U G m z.val)
    · change (signedDiagram U G).d (single _ 0 m (augmentation U G m z.val)) = 0
      rw [(signedDiagram U G).d_single]
      change single (Terms U G) 1 m (coboundary U G m 0 (augmentation U G m z.val)) +
        single (Terms U G) 0 (m+1) ((-1 : ℤ)^0 •
          differential U G m 0 (augmentation U G m z.val)) = 0
      have hz : Integral.SimplicialCochains.differential (union U : SSet) G m z.val = 0 :=
        z.property
      rw [augmentation_closed, ← augmentation_differential, hz,map_zero,
        smul_zero,single_zero,single_zero,add_zero]⟩

theorem union_class (m : ℕ) (z : SC (G := G) (union U : SSet) m) :
    unionTotalEquiv U G m (scClass G _ m z) = cls U G m (unionCycle U G m z) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact flip_single (fun p q ↦ Cochain U G p q) m 0 (augmentation U G m z.val)

variable {G}

def restrict {Y : SSet.{u}} (f : X ⟶ Y) (m : ℕ) (z : SC (G := G) Y m) : SC (G := G) X m :=
  ⟨Integral.SimplicialCochains.pullback G f m z.val,by
    change Integral.SimplicialCochains.differential X G m _ = 0
    rw [← Integral.SimplicialCochains.pullback_differential,
      show Integral.SimplicialCochains.differential Y G m z.val = 0 from z.property,map_zero]⟩

theorem pull_class {Y : SSet.{u}} (f : X ⟶ Y) (m : ℕ) (z : SC (G := G) Y m) :
    Integral.SimplicialCochains.cohomologyPullback G f m (scClass G _ m z) =
      scClass G _ m (restrict f m z) := rfl

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
