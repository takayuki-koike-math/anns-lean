module

public import ANNS.ChapterIII.TotalEquiv
public import ANNS.ChapterIII.ConeWeil
public import ANNS.ChapterIII.DivisorPullOpen

/-! # ANNS III.2.68. Reduced equation of the line over every smooth open in the punctured cone. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

namespace SmoothPart

variable (i : R ⟶ X) [LocallyRingedSpace.IsOpenImmersion i.val]

def eqn (p : R.space) : LocalRing R p :=
  if i.val.base p ∈ QuadraticCone.line then openStalk i p (germ (i.val.base p) 2) else 1

def chart (j : Fin 3) : Opens R.space :=
  ⟨{p | point (i.val.base p) j ≠ 0},isOpen_ne_fun
    ((continuous_apply j).comp (J.j.hom.continuous.comp i.val.base.hom.continuous)) continuous_const⟩

theorem off (p : R.space) (hp : p ∈ chart i 0) : eqn i p = 1 :=
  ite_eq_right (mt (on_line _).mp hp)

theorem on_y (p : R.space) (hp : p ∈ chart i 1) :
    Associated (eqn i p) (openStalk i p (germ (i.val.base p) 2)) := by
  by_cases he : i.val.base p ∈ QuadraticCone.line
  · rw [eqn,ite_eq_left he]
  have hz : point (i.val.base p) 2 ≠ 0 := by
    intro hz
    have h := mul_ne_zero (mt (on_line _).mpr he) (show point (i.val.base p) 1 ≠ 0 from hp)
    exact h ((relation _).trans (by rw [hz];ring))
  rw [eqn,ite_eq_right he]
  exact (associated_one_iff_isUnit.mpr ((unit_coordinate _ 2 hz).map (openStalk i p))).symm

variable (hv : ∀ p : R.space, i.val.base p ≠ vertex)

def equationFamily (hv : ∀ p : R.space, i.val.base p ≠ vertex) : Along.Family R where
  germ := eqn i
  local_eq p := by
    rcases cover _ (hv p) with h|h
    · refine ⟨chart i 0,h,1,fun q ↦ ?_⟩
      rw [off i q.val q.property,map_one]
    · refine ⟨chart i 1,h,read i (show chart i 1 ≤ pre i ⊤ from fun _ _ ↦ trivial)
        (coordinate 2),fun q ↦ ?_⟩
      rw [germ_read]
      exact on_y i q.val q.property

theorem reg : RegularFamily (equationFamily i hv) := by
  intro p
  change eqn i p ∈ (LocalRing R p)⁰
  unfold eqn
  split
  · exact regular_map (openStalk i p) (regular_germ _ 2)
  · exact one_mem _

end SmoothPart

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
