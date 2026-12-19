module

public import ANNS.ChapterIII.LefschetzPowers
public import ANNS.ChapterIII.ConstantHarmonicUnit
public import ANNS.ChapterIII.OddBetti

/-! # ANNS III.2.126. The harmonic representatives of the Kähler powers -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open Dolbeault

def omegaPower (j : ℕ) : (ProductBundle.bundle A 1).Form ⊤ j j := by
  let w := power g (unit A) j
  refine ⟨w.val,w.property,?_⟩
  simpa only [Nat.zero_add] using power_type g (v := unit A) (unit_type A) j

theorem omegaPower_succ (j : ℕ) :
    (ProductBundle.bundle A 1).asMixed ⊤ (j+1) (j+1) (omegaPower g (j+1)) =
    (omegaForm g (ProductBundle.bundle A 1) ⊤).wedge
      ((ProductBundle.bundle A 1).asMixed ⊤ j j (omegaPower g j)) :=
  wedge_eq g (power g (unit A) j)

theorem omegaPower_ne_zero [Nonempty X] (hg : g.Kahler) {j : ℕ} (hj : j ≤ n) :
    omegaPower g j ≠ 0 := by
  have h := power_ne_zero g (IsUnitaryFlat.trivial A 1).metric hg (v := unit A) (unit_type A)
    (lower_zero g (v := unit A) (unit_type A) (Or.inl rfl)) (unit_ne_zero A)
    (j := j) (by omega)
  exact fun e ↦ h ((congrArg ((ProductBundle.bundle A 1).asMixed ⊤ j j) e).trans (map_zero _))

variable [T2Space X] [CompactSpace X]

theorem power_harmonic (hg : g.Kahler) {v : P.MixedForm ⊤} (hv : box g u.metric ⊤ v = 0)
    (j : ℕ) : box g u.metric ⊤ (power g v j) = 0 := by
  induction j with
  | zero => exact hv
  | succ j ih => exact wedge_harmonic g u hg ih

def omegaHarmonic (hg : g.Kahler) (j : ℕ) :
    harmonic g (IsUnitaryFlat.trivial A 1).metric j j :=
  ⟨omegaPower g j,(Partners.kernel_iff g _ _).mpr
    (power_harmonic g (IsUnitaryFlat.trivial A 1) hg (unit_harmonic g) j)⟩

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
