module

public import ANNS.ChapterII.PullbackTensorStalk
public import ANNS.ChapterII.PullbackStalkShortExact

/-! # ANNS II.3.99, II.3.103–108. Check the canonical comparison, including at non-flat points. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackTensor

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk PullbackStalk
open TensorHom
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N P Q : Modules.Mod Y} {U V W T : Opens Y} {x : X}


variable (x : X)

theorem scalar_ext {L : Modules.Mod Y} {A : Type u} [AddCommGroup A]
    [Module (X.presheaf.stalk x) A]
    {p q : stalk ((inverse f).obj L) x →ₗ[X.presheaf.stalk x] A}
    (h : ∀ a : stalk L (atBase f x), p (linearEquiv f x L (pure f x L 1 a)) =
      q (linearEquiv f x L (pure f x L 1 a))) : p = q := by
  let := algebra f x
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (linearEquiv f x L).surjective z
  induction v using TensorProduct.inductionOn with
  | tmul r a =>
    have eq : r ⊗ₜ[Y.presheaf.stalk (atBase f x)] a = r • pure f x L 1 a := by
      rw [PullbackStalk.pure,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [eq,map_smul,map_smul,map_smul,h]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

theorem point_map (M N : Modules.Mod Y) :
    pointMap x (map f M N) = (distribute f M N x).toLinearMap := by
  let := algebra f x
  apply scalar_ext f x
  intro z
  obtain ⟨v,rfl⟩ := (tensorEquiv M N (atBase f x)).symm.surjective z
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨U,hx,s,t,rfl,rfl⟩ := two a b
    rw [tensorEquiv_symm_pure,one_germ,pointMap_germ,map_pure]
    exact (distribute_one f hx s t).symm
  | add a b ha hb =>
    rw [map_add]
    have e (v w : stalk ((Modules.tensor N).obj M) (atBase f x)) :
        pure f x _ 1 (v + w) = pure f x _ 1 v + pure f x _ 1 w :=
      TensorProduct.tmul_add _ _ _
    rw [e,map_add,map_add,map_add,ha,hb]

theorem map_isIso (M N : Modules.Mod Y) : IsIso (map f M N) := by
  have he (x : X) : Function.Bijective (pointMap x (map f M N)) := by
    rw [point_map]
    exact (distribute f M N x).bijective
  have := (TensorStalk.mono_iff (map f M N)).mpr (fun x ↦ (he x).1)
  have := (TensorStalk.epi_iff (map f M N)).mpr (fun x ↦ (he x).2)
  exact isIso_of_mono_of_epi _

def iso (M N : Modules.Mod Y) :
    (inverse f).obj ((Modules.tensor N).obj M) ≅ both f M N :=
  letI := map_isIso f M N
  asIso (map f M N)

end ANNS.ChapterII.Ringed.PullbackTensor
