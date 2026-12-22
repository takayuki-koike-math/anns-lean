module

public import ANNS.ChapterII.RingedFraming
public import ANNS.ChapterII.CechSignClass

/-! # ANNS III.2.204. Čech cochains of the module sheaf and their line frame coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Bundle

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {Y : RingedSpace.{0}} {M : Modules.Mod Y} {J : Type}
variable {U : J → Opens Y} {V W Z : Opens Y}

abbrev underlying (M : Modules.Mod Y) : AbSheaf (TopCat.of Y) :=
  (Underlying.forgetAb (Modules.ring Y)).obj M

abbrev Cochains (M : Modules.Mod Y) (U : J → Opens Y) (q : ℕ) :=
  Comparison.A (underlying M) U q

abbrev differential (M : Modules.Mod Y) (U : J → Opens Y) :=
  d (underlying M) U 0

abbrev component (s : Cochains M U 0) (i : J) : sec M (U i) :=
  OrderedCech.point (underlying M).obj U s i le_rfl

abbrev overlap (t : Cochains M U 1) (i j : J) : sec M (U i ⊓ U j) :=
  edge (underlying M).obj U t i j inf_le_left inf_le_right

theorem restrict_component (s : Cochains M U 0) (i : J) (h : V ≤ U i) :
    resM h (component s i) = OrderedCech.point (underlying M).obj U s i h := by
  exact res_res (underlying M).obj _ _ _

theorem overlap_d (s : Cochains M U 0) (i j : J) :
    overlap (differential M U s) i j =
      resM inf_le_right (component s j) - resM inf_le_left (component s i) := by
  rw [restrict_component,restrict_component]
  exact delta_zero (underlying M).obj U s i j inf_le_left inf_le_right

theorem scalar_change (e : Frame M V) (f : Frame M W) (h : Z ≤ V) (k : Z ≤ W)
    (a : sec M Z) :
    val e h a = coeff e f h k * val f k a := by
  rw [mul_comm,coeff,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,vec_val]

variable (b : ∀ i, Frame M (U i))

abbrev zeroCoord (s : Cochains M U 0) (i : J) :=
  val (b i) le_rfl (component s i)

abbrev oneCoord (t : Cochains M U 1) (i j : J) :=
  val (b i) (show U i ⊓ U j ≤ _ from inf_le_left) (overlap t i j)

abbrev factor (i j : J) :=
  coeff (b i) (b j) (show U i ⊓ U j ≤ _ from inf_le_left) inf_le_right

theorem coordinate_delta (s : Cochains M U 0) (i j : J) :
    oneCoord b (differential M U s) i j =
      factor b i j * resR inf_le_right (zeroCoord b s j) -
        resR inf_le_left (zeroCoord b s i) := by
  unfold oneCoord
  rw [overlap_d,map_sub,scalar_change (b i) (b j) inf_le_left inf_le_right]
  unfold zeroCoord
  rw [← val_res,← val_res]

end ANNS.ChapterIII.UedaEstimate.Bundle
