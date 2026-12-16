module

public import ANNS.ChapterII.FrameGermsChart
public import ANNS.ChapterII.PullbackStalkGerm
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # ANNS II.3.99, II.3.103–104. The adjunction unit transports a local frame to one over the preimage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FramePullback

open Modules Descent Descent.Frame RankDescent PullbackStalk Twist.LocalCoordinates
open scoped TensorProduct Classical
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N : Modules.Mod Y} {U V T D : Opens Y} {W : Opens X} {r s : ℕ}
    {I : Type u} [Fintype I]

variable (e : InternalHom.Chart M U I)

def baseBasis (x : X) (hx : x ∈ preimage f U) :
    Module.Basis I (X.presheaf.stalk x) (stalk ((inverse f).obj M) x) :=
  letI := algebra f x
  ((StalkHom.germBasis e (show atBase f x ∈ U from hx)).baseChange (X.presheaf.stalk x)).map
    (linearEquiv f x M)

theorem baseBasis_apply (x : X) (hx : x ∈ preimage f U) (i : I) :
    baseBasis f e x hx i = germ ((inverse f).obj M) hx (pullSection f M U (e.basis le_rfl i)) := by
  let := algebra f x
  rw [baseBasis,Module.Basis.map_apply,Module.Basis.baseChange_apply,
    StalkHom.germBasis_apply,StalkHom.vector]
  exact one_germ f x M (show atBase f x ∈ U from hx) _

def data : FrameGerms.Data ((inverse f).obj M) (preimage f U) I where
  v i := pullSection f M U (e.basis le_rfl i)
  atPoint := baseBasis f e
  agree := baseBasis_apply f e

def chart : InternalHom.Chart ((inverse f).obj M) (preimage f U) I := (data f e).chart

theorem basis (h : W ≤ preimage f U) (i : I) :
    (chart f e).basis h i = resM h (pullSection f M U (e.basis le_rfl i)) :=
  (data f e).chart_basis h i

abbrev le (k : T ≤ U) : preimage f T ≤ preimage f U :=
  ((Opens.map f.hom.base).map (homOfLE k)).le

theorem basis_preimage (k : T ≤ U) (i : I) :
    (chart f e).basis (le f k) i = pullSection f M T (e.basis k i) := by
  rw [basis,← pullSection_res f M k,e.basis_res]

end ANNS.ChapterII.Ringed.FramePullback
