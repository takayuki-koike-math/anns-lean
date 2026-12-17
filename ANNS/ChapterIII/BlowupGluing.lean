module

public import ANNS.ChapterIII.BlowupNeighborhood

/-! # ANNS III.2.15. Compatibility of the two open pieces. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable [T1Space X]

def pieces : Bool → Patching.Piece (Points p n)
  | false => ⟨TopCat.of X,A,away p n,isClosed_singleton.isOpen_compl⟩
  | true => ⟨TopCat.of (Model n),modelAtlas n,c.inside,
      c.e.open_target.preimage (continuous_beta (basis n))⟩

theorem enter : (c.pieces false).Compatible (c.pieces true) := by
  intro x hx he
  change x ≠ p at hx
  change base ((away p n).symm x) ∈ c.e.source at he
  have eq (y : X) : base ((away p n).symm y) = y := base_place _ _
  rw [eq] at he
  constructor
  · filter_upwards [c.e.open_source.eventually_mem he] with y hy
    change base ((away p n).symm y) ∈ c.e.source
    rwa [eq]
  · exact lift_regular (basis n) (c.good he) (mt (c.eq_iff he).mp hx)
      (Eventually.of_forall fun y ↦ (c.beta_toLocal _).trans (congrArg c.e (eq y)))

theorem leave : (c.pieces true).Compatible (c.pieces false) := by
  intro w hw he
  change beta (basis n) w ∈ c.e.target at hw
  change base (c.ofLocal w) ≠ p at he
  rw [c.base_ofLocal] at he
  have h : (modelAtlas n).RegularAt (plain (n+1)) (beta (basis n)) w :=
    ⟨(continuous_beta (basis n)).continuousAt,good_beta _ w⟩
  have hg := (c.inverse hw).comp h
  constructor
  · filter_upwards [hg.1.eventually_ne he] with v hv
    change base (c.ofLocal v) ≠ p
    rw [c.base_ofLocal]
    exact hv
  · exact hg.congr (Eventually.of_forall fun v ↦ (c.base_ofLocal v).symm)

def cover : Patching.Cover (Points p n) Bool where
  patch := c.pieces
  cover z := by
    by_cases h : base z = p
    · exact ⟨true,show base z ∈ c.e.source from h.symm ▸ c.mem⟩
    exact ⟨false,h⟩
  compat i j := by
    cases i <;> cases j
    · exact Patching.Piece.self _
    · exact c.enter
    · exact c.leave
    · exact Patching.Piece.self _

abbrev space : TopCat.{0} := c.cover.space

abbrev atlas : Atlas c.space := c.cover.atlas

def proj (z : c.space) : X := base (n := n) z

abbrev inner : OpenPartialHomeomorph c.space (Model n) := c.cover.window true

abbrev outer : OpenPartialHomeomorph c.space X := c.cover.window false

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
