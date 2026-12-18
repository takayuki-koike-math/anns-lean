module

public import Oka.FibreTensorFunctor

/-! Reduction with an arbitrary chosen representative still sends the class of one to the quotient map and respects scalar actions. -/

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

variable {D : Action R F q} {I : Ideal R} {a : F ⟶ G} (r : Reduction D I a)

include r in
theorem cyclic_mk (s : R) : cyclic I a D (Ideal.Quotient.mk I s) = D.scalar s ≫ a := by
  apply FibreTensor.ext D
  intro x z
  rw [cyclic,AbPoint.comp,AbPoint.comp,D.at_point,D.at_point]
  rw [← sub_eq_zero,← map_sub,← map_sub,← sub_smul]
  apply ((r x).2 _).mpr
  exact Submodule.smul_mem_smul (Ideal.Quotient.eq.mp (rep_spec I (Ideal.Quotient.mk I s)))
    Submodule.mem_top

include r in
theorem cyclic_one : cyclic I a D 1 = a := by
  apply FibreTensor.ext D
  intro x z
  rw [← map_one (Ideal.Quotient.mk I),cyclic_mk r,AbPoint.comp,D.at_point,one_smul]

theorem Stalks.sum_comp {u : E → (F ⟶ G)} (s : Stalks D u)
    {n : ℕ} (a : F ⟶ L) (b : Fin n → (L ⟶ G)) (v : Fin n → E)
    (t : ∀ i, a ≫ b i = u (v i)) : a ≫ (∑ i, b i) = u (∑ i, v i) := by
  rw [Preadditive.comp_sum,s.sum]
  exact Finset.sum_congr rfl (fun i _ => t i)
end Oka.Grauert.FibreTensor
