module

public import ANNS.ChapterIII.FreeRestriction
public import Mathlib.Data.Matrix.Mul

/-! # ANNS III.1.40. Rectangular matrices with entries on an arbitrary open -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open SheafOfModules
open Oka.Transfer (ρ rst)

variable {P Q : Type} [Fintype P]
def matrixColumns (R : RingSheaf X) (A : Matrix P Q (Coeff R U)) (j : Q) :
    Sec (free (R := R) P) U :=
  freeVector R U (fun i ↦ A i j)

/-- The actual map of finite free modules on the slice. -/
def matrixMap (R : RingSheaf X) (A : Matrix P Q (Coeff R U)) :
    free (R := R.over U) Q ⟶ free P :=
  columns (free P) (matrixColumns R A) ≫ (freeOverIso R U P).inv

theorem matrixMap_basis (A : Matrix P Q (Coeff R U)) (D : Over U) (j : Q) :
    (matrixMap R A).val.app (op D) (freeBasisSection (R.over U) D j) =
      freeVector (R.over U) D (fun i ↦ ρ R D.hom.le (A i j)) := by
  classical
  have e : ∀ a : P → Coeff R D.left,
      (freeOverIso R U P).hom.val.app (op D) (freeVector (R.over U) D a) =
        freeVector R D.left a := by
    intro a
    unfold freeVector
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (map_smul _ _ _).trans (congrArg
        (fun z : Sec (free (R := R) P) D.left ↦ a i • z) (freeOverIso_basis R D i))
  have ee := columns_apply (matrixColumns R A) D j
  change _ = res (free P) D.hom (freeVector R U (fun i ↦ A i j)) at ee
  rw [freeVector_res] at ee
  let h := freeOverIso R U P
  let v := freeVector (R.over U) D (fun i ↦ ρ R D.hom.le (A i j))
  have eq : (columns (free P) (matrixColumns R A)).val.app (op D)
      (freeBasisSection (R.over U) D j) = h.hom.val.app (op D) v := ee.trans (e _).symm
  refine (congrArg (fun y ↦ h.inv.val.app (op D) y) eq).trans ?_
  exact congrArg (fun f ↦ f.val.app (op D) v) h.hom_inv_id

variable [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The left-module convention places the vector coefficients on the left. -/
theorem matrixMap_apply (A : Matrix P Q (Coeff R U)) (D : Over U)
    (a : Q → Coeff R D.left) (i : P) :
    freeCoordinate (R.over U) D i
      ((matrixMap R A).val.app (op D) (freeVector (R.over U) D a)) =
        ∑ j, a j * ρ R D.hom.le (A i j) := by
  rw [freeHom_apply]
  simp only [freeCoordinate_vector]
  unfold freeCoordinate
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  exact congrArg (fun c ↦ a j * c)
    ((congrArg (freeCoordinate (R.over U) D i) (matrixMap_basis A D j)).trans
      (freeCoordinate_vector (R.over U) D _ i))

/-- Usual matrix-times-column notation when the local ring is commutative. -/
theorem matrixMap_mulVec (A : Matrix P Q (Coeff R U)) (D : Over U)
    (comm : ∀ a b : Coeff R D.left, a * b = b * a)
    (a : Q → Coeff R D.left) :
    (fun i ↦ freeCoordinate (R.over U) D i
      ((matrixMap R A).val.app (op D) (freeVector (R.over U) D a))) =
        (A.map (ρ R D.hom.le)).mulVec a := by
  funext i
  rw [matrixMap_apply]
  exact Finset.sum_congr rfl fun j _ ↦ comm _ _

end ANNS.ChapterIII.Coherence

namespace ANNS.ChapterIII
open Coherence
variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {U : Opens X} {p q : ℕ}

/-- ANNS v1.2, Lemma III.1.40, pp.387–388. No rank positivity assumptions. -/
theorem lemma_1_40 (h : CoherentRing R) (A : Matrix (Fin p) (Fin q) (Coeff R U)) :
    LocallyFinitelyGenerated ((Slice.realize R U).obj (kernel (matrixMap R A))) :=
  kernel_free h _

end ANNS.ChapterIII
