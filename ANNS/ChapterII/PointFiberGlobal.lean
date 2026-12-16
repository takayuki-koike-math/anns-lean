module

public import ANNS.ChapterII.PullbackStalkGerm
public import ANNS.ChapterII.RingedInverseImage

/-! # ANNS II.3.98, II.3.107, II.3.110. Global sections on a one-point space are the stalk, compatibly with morphisms and scalars. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

variable [Subsingleton X] (M : Modules.Mod X)

theorem global_bijective :
    Function.Bijective (germ M (show x ∈ (⊤ : Opens X) from True.intro)) := by
  let P : X.carrier.Presheaf AddCommGrpCat.{u} := M.val.presheaf
  constructor
  · intro s t h
    obtain ⟨W,hw,i,j,he⟩ := P.germ_eq x True.intro True.intro s t h
    have : W = ⊤ := top_unique (fun y _ ↦ (Subsingleton.elim x y) ▸ hw)
    subst W
    rw [Subsingleton.elim i (𝟙 _),Subsingleton.elim j (𝟙 _),op_id,P.map_id] at he
    exact he
  · intro z
    obtain ⟨U,hu,s,rfl⟩ := P.exists_germ_eq z
    have : U = ⊤ := top_unique (fun y _ ↦ (Subsingleton.elim x y) ▸ hu)
    subst U
    exact ⟨s,rfl⟩

def globalGerm : sec M ⊤ ≃+ stalk M x :=
  AddEquiv.ofBijective _ (global_bijective x M)

def globalScalar : R X ⊤ ≃+* X.presheaf.stalk x :=
  RingEquiv.ofBijective (germR (X := X) (x := x) (T := ⊤) True.intro)
    (germ_point_bijective x X.presheaf)

theorem globalGerm_smul (a : R X ⊤) (z : sec M ⊤) :
    globalGerm x M (a • z) = globalScalar x a • globalGerm x M z :=
  germ_smul True.intro a z

theorem globalGerm_map {N : Modules.Mod X} (g : M ⟶ N) (z : sec M ⊤) :
    globalGerm x N (g.val.app (op ⊤) z) =
      TensorStalk.pointMap x g (globalGerm x M z) :=
  (TensorStalk.pointMap_germ g True.intro z).symm

theorem globalGerm_restrict (h : x ∈ V) (z : sec M V) (k : ⊤ ≤ V) :
    globalGerm x M (resM k z) = germ M h z :=
  germ_res k z True.intro

end ANNS.ChapterII.Ringed.PointFiber
