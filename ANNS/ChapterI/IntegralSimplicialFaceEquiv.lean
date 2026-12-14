module

public import ANNS.ChapterI.IntegralSimplicialCochainIso
public import ANNS.ChapterI.SimplicialFaceEquiv

/-! # Actual cochain comparison across universe levels

A degreewise bijection of simplices commuting with actual faces gives
the literal cochain and cohomology equivalences. This allows the model
space and the manifold to live in different universes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.Integral.SimplicialCochains

universe u v w

structure FaceEquiv (X : SSet.{u}) (Y : SSet.{v}) where
  toEquiv : ∀ n,X _⦋n⦌ ≃ Y _⦋n⦌
  face : ∀ n (i : Fin (n+2)) (s : X _⦋n+1⦌),
    toEquiv n (X.δ i s)=Y.δ i (toEquiv (n+1) s)

def fromFaceEquiv {X : SSet.{u}} {Y : SSet.{v}}
    (e : ANNS.SimplicialCochains.FaceEquiv X Y) : FaceEquiv X Y :=
  ⟨e.toEquiv,e.face⟩

namespace FaceEquiv
variable {X : SSet.{u}} {Y : SSet.{v}} (e : FaceEquiv X Y)

def symm : FaceEquiv Y X where
  toEquiv n := (e.toEquiv n).symm
  face n i s := by
    apply (e.toEquiv n).injective
    rw [Equiv.apply_symm_apply,e.face,Equiv.apply_symm_apply]

variable (F : Type w) [AddCommGroup F]

def cochainEquiv (n : ℕ) : Cochain Y F n ≃ₗ[ℤ] Cochain X F n where
  toFun c s := c (e.toEquiv n s)
  invFun c s := c ((e.toEquiv n).symm s)
  left_inv c := by funext s; exact congrArg c ((e.toEquiv n).apply_symm_apply s)
  right_inv c := by funext s; exact congrArg c ((e.toEquiv n).symm_apply_apply s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cochainEquiv_d (n : ℕ) (c : Cochain Y F n) :
    cochainEquiv e F (n+1) (differential Y F n c)=differential X F n (cochainEquiv e F n c) := by
  funext s
  change differential Y F n c (e.toEquiv (n+1) s)=_
  rw [differential_apply,differential_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : F ↦ (-1 : ℤ)^i.val • a) (congrArg c (e.face n i s).symm)

def cohomologyEquiv (n : ℕ) : Cohomology Y F n ≃ₗ[ℤ] Cohomology X F n :=
  NonnegativeCohomology.cohomologyEquiv (differential Y F) (differential_square Y F)
    (differential X F) (differential_square X F) (cochainEquiv e F) (cochainEquiv_d e F) n

end FaceEquiv

variable {X Y : SSet.{u}} {X' Y' : SSet.{v}} (F : Type w) [AddCommGroup F]
    (eX : FaceEquiv X X') (eY : FaceEquiv Y Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : ∀ n (s : X _⦋n⦌),eY.toEquiv n (f.app _ s)=g.app _ (eX.toEquiv n s))

include h in
theorem faceEquiv_cohomology_square (n : ℕ) (x : Cohomology Y' F n) :
    cohomologyPullback F f n (eY.cohomologyEquiv F n x)=
      eX.cohomologyEquiv F n (cohomologyPullback F g n x) := by
  obtain ⟨c,rfl⟩ := (NonnegativeCohomology.boundaries (differential Y' F) (differential_square Y' F) n).mkQ_surjective x
  apply congrArg (NonnegativeCohomology.classOf (differential X F) (differential_square X F) n)
  apply Subtype.ext
  funext s
  exact congrArg c.val (h n s)

include h in
theorem cohomologyPullback_bijective_of_faceEquiv (n : ℕ)
    (hg : Function.Bijective (cohomologyPullback F g n)) :
    Function.Bijective (cohomologyPullback F f n) := by
  have he : cohomologyPullback F f n=(eX.cohomologyEquiv F n).toLinearMap.comp
      ((cohomologyPullback F g n).comp (eY.cohomologyEquiv F n).symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (eY.cohomologyEquiv F n).surjective x
    change cohomologyPullback F f n (eY.cohomologyEquiv F n y)=
      eX.cohomologyEquiv F n (cohomologyPullback F g n
        ((eY.cohomologyEquiv F n).symm (eY.cohomologyEquiv F n y)))
    rw [LinearEquiv.symm_apply_apply]
    exact faceEquiv_cohomology_square F eX eY f g h n y
  rw [he]
  exact (eX.cohomologyEquiv F n).bijective.comp (hg.comp (eY.cohomologyEquiv F n).symm.bijective)

end ANNS.Integral.SimplicialCochains
