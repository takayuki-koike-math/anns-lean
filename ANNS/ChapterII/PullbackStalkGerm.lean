module

public import ANNS.ChapterII.PullbackStalkComparison

/-! # ANNS II.3.99 and II.3.107. Identify the isomorphism by the germ of the adjunction unit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

variable (M : Modules.Mod Y)

def pure (a : X.presheaf.stalk x) (z : stalk M (atBase f x)) : base f x M :=
  letI := algebra f x
  a ⊗ₜ[Y.presheaf.stalk (atBase f x)] z

theorem one_germ (hu : atBase f x ∈ U) (v : sec M U) :
    linearEquiv f x M (pure f x M 1 (germ M hu v)) =
      germ ((inverse f).obj M) (show x ∈ preimage f U from hu) (pullSection f M U v) := by
  have he := comparison_hom f x M
  rw [atExtension,Adjunction.homEquiv_ofNatIsoRight_apply,atPullback,Adjunction.comp_unit_app] at he
  simp only [Adjunction.comp_homEquiv] at he
  rw [Sky.adjunction,Adjunction.mkOfHomEquiv_homEquiv] at he
  let A := (point x).obj ((inverse f).obj M)
  exact congrArg (fun u : M ⟶ push f x A ↦ Sky.read x A
    (U := preimage f U) (u.val.app (op U) v) hu) he

theorem pure_germ (a : X.presheaf.stalk x) (hu : atBase f x ∈ U) (v : sec M U) :
    linearEquiv f x M (pure f x M a (germ M hu v)) =
      a • germ ((inverse f).obj M) (show x ∈ preimage f U from hu) (pullSection f M U v) := by
  rw [← one_germ,← map_smul]
  apply congrArg (linearEquiv f x M)
  let := algebra f x
  change a ⊗ₜ[Y.presheaf.stalk (atBase f x)] germ M hu v =
    a • ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (atBase f x)] germ M hu v)
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem pullSection_natural {N : Modules.Mod Y} (g : M ⟶ N) (v : sec M U) :
    pullSection f N U (g.val.app (op U) v) =
      ((inverse f).map g).val.app (op (preimage f U)) (pullSection f M U v) :=
  congrArg (fun a : M ⟶ (direct f).obj ((inverse f).obj N) ↦ a.val.app (op U) v)
    ((proposition_3_99_ii f).unit.naturality g)

theorem pure_natural {N : Modules.Mod Y} (g : M ⟶ N)
    (a : X.presheaf.stalk x) (z : stalk M (atBase f x)) :
    linearEquiv f x N (pure f x N a (pointMap (atBase f x) g z)) =
      pointMap x ((inverse f).map g) (linearEquiv f x M (pure f x M a z)) := by
  obtain ⟨U,_,hu,v,rfl⟩ := rep (show atBase f x ∈ (⊤ : Opens Y) from trivial) z
  rw [pointMap_germ,pure_germ,pure_germ,map_smul,pointMap_germ,pullSection_natural]

end ANNS.ChapterII.Ringed.PullbackStalk
