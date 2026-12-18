module

public import Oka.FlatRowSupport

/-! Morphisms given by a row and by a matrix, and their action on coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N L : SheafOfModules.{0} R} {n m : ℕ}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

def sumMap (a : Fin n → (M ⟶ N)) : copies M n ⟶ N :=
  biproduct.desc (f := fun _ : Fin n => M) a

def matrixMap (a : Fin m → Fin n → (M ⟶ N)) : copies M m ⟶ copies N n :=
  biproduct.lift (f := fun _ : Fin n => N) fun i => sumMap (fun j => a j i)

theorem sumMap_in (a : Fin n → (M ⟶ N)) (i : Fin n) :
    putAt M i ≫ sumMap a = a i :=
  biproduct.ι_desc _ _

theorem matrixMap_out (a : Fin m → Fin n → (M ⟶ N)) (i : Fin n) :
    matrixMap a ≫ takeAt N i = sumMap (fun j => a j i) :=
  biproduct.lift_π _ _

theorem sumMap_eq (a : Fin n → (M ⟶ N)) :
    sumMap a = ∑ i, takeAt M i ≫ a i := by
  rw [← Category.id_comp (sumMap a),← biproduct.total,Preadditive.sum_comp]
  simp only [Category.assoc,sumMap,biproduct.ι_desc,takeAt]

theorem matrixMap_zero (a : Fin m → Fin n → (M ⟶ N)) (b : Fin n → (N ⟶ L))
    (h : ∀ j, ∑ i, a j i ≫ b i = 0) : matrixMap a ≫ sumMap b = 0 := by
  apply biproduct.hom_ext'
  intro j
  rw [sumMap_eq b, Preadditive.comp_sum, Preadditive.comp_sum,comp_zero]
  refine Eq.trans ?_ (h j)
  apply Finset.sum_congr rfl
  intro i _
  rw [← Category.assoc (matrixMap a),matrixMap_out,sumMap,biproduct.ι_desc_assoc]

variable (V : Values R)

theorem Values.apply_sum (a : Fin n → (M ⟶ N)) (x : V.space (copies M n)) :
    V.map (sumMap a) x = ∑ i, V.map (a i) (V.map (takeAt M i) x) := by
  rw [sumMap_eq,V.sum]
  simp only [V.comp]

theorem Values.apply_matrix (a : Fin m → Fin n → (M ⟶ N)) (x : V.space (copies M m)) (i : Fin n) :
    V.map (takeAt N i) (V.map (matrixMap a) x) =
      ∑ j, V.map (a j i) (V.map (takeAt M j) x) := by
  rw [← V.comp,matrixMap_out,V.apply_sum]
end Oka.Grauert.Perfect
