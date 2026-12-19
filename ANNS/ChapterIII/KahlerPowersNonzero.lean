module

public import ANNS.ChapterIII.KahlerPowerForms

/-! # ANNS III.2.126. Nonvanishing of every Kähler power, including the zeroth and top powers -/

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
variable [T2Space X] [CompactSpace X]
def dolPower (hg : g.Kahler) (j : ℕ) : Dol (ProductBundle.bundle A 1) j j :=
  harmonicIso g (IsUnitaryFlat.trivial A 1).metric j j (omegaHarmonic g hg j)

def kahlerClass (hg : g.Kahler) (j : ℕ) : Group (IsUnitaryFlat.trivial A 1) (j+j) :=
  pureMap g (IsUnitaryFlat.trivial A 1) hg (p := j) (q := j) rfl (dolPower g hg j)

theorem kahlerClass_value (hg : g.Kahler) (j : ℕ) :
    ∃ w : cycles (IsUnitaryFlat.trivial A 1) (j+j), w.val = power g (unit A) j ∧
    toClass (IsUnitaryFlat.trivial A 1) (j+j) w = kahlerClass g hg j := by
  let u := IsUnitaryFlat.trivial A 1
  let y : DCycles (ProductBundle.bundle A 1) j j :=
    ⟨omegaPower g j,Hodge.harmonic_closed g u.metric j j (omegaHarmonic g hg j)⟩
  have e := (killed_by_all g u hg (power_harmonic g u hg (unit_harmonic g) j)).2.2.2.2.1
  exact ⟨pureCycle u (v := omegaPower g j) e rfl,rfl,(pureMap_value g u hg rfl y e).symm⟩

variable [Nonempty X] {j : ℕ}

theorem dolPower_ne_zero (hg : g.Kahler) (hj : j ≤ n) : dolPower g hg j ≠ 0 := by
  intro e
  have hz := (harmonicIso g (IsUnitaryFlat.trivial A 1).metric j j).injective
    (e.trans (map_zero _).symm)
  exact omegaPower_ne_zero g hg hj (congrArg Subtype.val hz)

theorem kahlerClass_ne_zero (hg : g.Kahler) (hj : j ≤ n) : kahlerClass g hg j ≠ 0 := by
  let u := IsUnitaryFlat.trivial A 1
  intro e
  have hi := pureMap_injective g u hg (p := j) (q := j) rfl
  exact dolPower_ne_zero g hg hj (hi (e.trans (map_zero _).symm))

theorem diagonal_pos (hg : g.Kahler) (hj : j ≤ n) : 0 < number A j j := by
  let := finite_piece g (IsUnitaryFlat.trivial A 1).metric j j
  let : Nontrivial (Dol (ProductBundle.bundle A 1) j j) := ⟨⟨_,_,dolPower_ne_zero g hg hj⟩⟩
  exact Module.finrank_pos

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
