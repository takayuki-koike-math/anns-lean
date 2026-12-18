module

public import Oka.FibreTensorGenerators

/-! Factoring the maps of a finite family through copies of the sheaf quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {n : ℕ} {D : Action R F q} {u : E → (F ⟶ G)} {I : Ideal R} {a : F ⟶ L}

theorem multiply (b : Fin n → (F ⟶ L)) (c : Fin n → (L ⟶ G)) :
    column b ≫ row c = ∑ i, b i ≫ c i := by
  have t : row c = ∑ i, get L i ≫ c i := by
    rw [← Category.id_comp (row c),← biproduct.total,Preadditive.sum_comp]
    simp only [Category.assoc,row,biproduct.ι_desc,AbPoint.get]
  rw [t,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc,column_get]

theorem Stalks.sum (h : Stalks D u) (v : Fin n → E) :
    u (∑ i, v i) = ∑ i, u (v i) :=
  map_sum (show E →+ (F ⟶ G) from ⟨⟨u,h.zero⟩,h.add⟩) v _

theorem presentation (r : Reduction D I a) (t : ∀ s ∈ I, ∀ y : E, s • y = 0)
    (h : Stalks D u) (v : Fin n → E) :
    ∃ j : copies L n ⟶ G, ∀ y, columns n (cyclic I a D) y ≫ j = u (combine I t v y) := by
  choose w hw using fun i => h.factor r (v i) (fun s hs => t s hs _)
  refine ⟨row w,fun y => ?_⟩
  change column _ ≫ row w = u (∑ i, rep I (y i) • v i)
  rw [multiply,h.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cyclic,Category.assoc,hw,h.smul]
end Oka.Grauert.FibreTensor
