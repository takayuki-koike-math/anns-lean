module

public import ANNS.ChapterII.PointFiberFunctor
public import ANNS.ChapterII.PointFiberCoordinates
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Nakayama

/-! # ANNS II.3.98, II.3.107, II.3.110. Test surjectivity on fibers by Nakayama's lemma. -/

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

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
attribute [local instance] fiberModule
variable {S : LocRingSpC} (y : S.space) {M N : Modules.Mod S.space.toRingedSpace} (g : M ⟶ N)

theorem free_stalk (h : FiniteLocallyFree M) : Module.Free (S.space.presheaf.stalk y) (stalk M y) := by
  obtain ⟨U,hu,r,⟨e⟩⟩ := locally_trivial h y
  exact Module.Free.of_basis (StalkHom.germBasis e.toChart hu)

theorem finite_stalk (h : FiniteLocallyFree M) : Module.Finite (S.space.presheaf.stalk y) (stalk M y) := by
  obtain ⟨U,hu,r,⟨e⟩⟩ := locally_trivial h y
  exact Module.Finite.of_basis (StalkHom.germBasis e.toChart hu)

theorem surjective (h : Function.Surjective (pointMap y g)) :
    Function.Surjective (fiberMap y g) := by
  intro z
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨t,rfl⟩ := h s
  exact ⟨Submodule.Quotient.mk t,fiberMap_mk y g t⟩

theorem surjective_iff [Module.Finite (S.space.presheaf.stalk y) (stalk N y)] :
    Function.Surjective (fiberMap y g) ↔ Function.Surjective (pointMap y g) := by
  refine ⟨fun h ↦ ?_,surjective y g⟩
  apply (pointMap y g).surjective_of_surjective_comp_mkQ
    (IsLocalRing.maximalIdeal _) (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  intro z
  obtain ⟨t,ht⟩ := h z
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  exact ⟨s,(fiberMap_mk y g s).symm.trans ht⟩

theorem epi_of_surjective_iff (h : ∀ y : S.space, Module.Finite (S.space.presheaf.stalk y) (stalk N y)) :
    Epi g ↔ ∀ y : S.space, Function.Surjective (fiberMap y g) :=
  (TensorStalk.epi_iff g).trans (forall_congr' fun y ↦
    let := h y
    (surjective_iff y g).symm)

theorem epi_iff (h : FiniteLocallyFree N) :
    Epi g ↔ ∀ y : S.space, Function.Surjective (fiberMap y g) :=
  epi_of_surjective_iff g (fun y ↦ finite_stalk y h)

end ANNS.ChapterII.Ringed.PointFiber
