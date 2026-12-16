module

public import ANNS.ChapterII.PeriodEdgeOrdinary
public import ANNS.ChapterI.SmoothSubdivisionSmall
public import ANNS.ChapterI.SmoothSingularOrdinaryPeriods

/-! # ANNS II.3.81–84. Small smooth simplices detect equality of cohomology classes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped ContDiff Manifold Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)

open SmoothSingular
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]


abbrev CC (X : SSet.{0}) (m : ℕ) :=
  NonnegativeCohomology.cycles (SimplicialCochains.differential X ℂ) m

abbrev complexClass (X : SSet.{0}) (m : ℕ) :=
  NonnegativeCohomology.classOf _ (SimplicialCochains.differential_square X ℂ) m

theorem coefficient_d {X : SSet.{0}} {m : ℕ} (v : X _⦋m⦌ → ℂ) :
    Integral.SimplicialCochains.differential X ℂ m v =
      SimplicialCochains.differential X ℂ m v := by
  funext σ
  rw [Integral.SimplicialCochains.differential_apply,SimplicialCochains.differential_apply]

def toSC {X : SSet.{0}} {m : ℕ} (z : CC X m) : SC X m := ⟨z.val,(coefficient_d z.val).trans z.property⟩
def toCC {X : SSet.{0}} {m : ℕ} (z : SC X m) : CC X m := ⟨z.val,(coefficient_d z.val).symm.trans z.property⟩

theorem as_complex {X : SSet.{0}} {m : ℕ} (v w : SC X m)
    (e : scClass _ m v = scClass _ m w) :
    complexClass _ m (toCC v) = complexClass _ m (toCC w) := by
  cases m with
  | zero => exact e
  | succ n =>
    obtain ⟨a,ha⟩ := (Submodule.Quotient.eq _).mp e
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨a,Subtype.ext ?_⟩
    exact (coefficient_d (X := X) (m := n) a).symm.trans (congrArg Subtype.val ha)

theorem restriction_to_complex {X Y : SSet.{0}} (f : X ⟶ Y) {m : ℕ} (v : SC Y m) :
    complexClass _ m (toCC (pull f m v)) =
      SimplicialCochains.cohomologyPullback ℂ f m (complexClass _ m (toCC v)) := rfl

abbrev smooth := family (patches U) (subcomplex E M).ι

theorem small_eq : union (smooth U E) = SmoothSubdivision.cover E M (sets U) :=
  union_family _ _

variable (hu : iSup U = ⊤)

include hu in
theorem detect {m : ℕ} (v w : SC (simplicial E M) m)
    (e : unionTotalEquiv (smooth U E) ℂ m
        (scClass _ m (pull (union (smooth U E)).ι m v)) =
      unionTotalEquiv (smooth U E) ℂ m
        (scClass _ m (pull (union (smooth U E)).ι m w))) :
    complexClass _ m (toCC v) = complexClass _ m (toCC w) := by
  have hh := as_complex _ _ ((unionTotalEquiv (smooth U E) ℂ m).injective e)
  rw [restriction_to_complex,restriction_to_complex,small_eq] at hh
  exact (SmoothSubdivision.restriction_bijective E M (sets U)
    (fun i ↦ (U i).isOpen) (covers hu) ℂ m).1 hh

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem ordinary_value (m : ℕ) (a : ordinary (M := M) m) :
    ordinarySmoothEquiv E M m (singularClass m a) =
      complexClass _ m (toCC (pull (subcomplex E M).ι m a)) := by
  have h : singularClass (M := M) m a =
      ANNS.AlgebraicTopology.singularFunctionCohomologyEquiv M ℂ m
        (complexClass _ m (toCC a)) := by cases m <;> rfl
  rw [h, ordinarySmoothEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

end ANNS.ChapterII.CechPeriod
