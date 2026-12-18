module

public import Oka.FibreTensorFree
public import Oka.AbPointDescent

/-! Tensor families generate their target sheaves and admit presentations by finite rows when the parameter module is finite. -/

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

variable {D : Action R F q} {u : E → (F ⟶ G)} {w : E' → (F ⟶ L)}

theorem Stalks.hom_ext (t : Stalks D u) {a b : G ⟶ L}
    (h : ∀ y, u y ≫ a = u y ≫ b) : a = b := by
  apply AbPoint.ext
  intro x z
  obtain ⟨e,he⟩ := t x
  obtain ⟨y,rfl⟩ := e.surjective z
  induction y using TensorProduct.inductionOn with
  | add s v hs hv => rw [map_add,map_add,map_add,hs,hv]
  | tmul s v =>
    rw [he,apply_stalk,← AbPoint.comp,← AbPoint.comp,h]

theorem Stalks.by_row (t : Stalks D u) {n : ℕ} (l : (Fin n → R) →ₗ[R] E) :
    ∃ a : copies F n ⟶ G, ∀ y, columns n D.scalar y ≫ a = u (l y) := by
  let b := Pi.basisFun R (Fin n)
  refine ⟨row (fun i => u (l (b i))),fun y => ?_⟩
  have e : l y = ∑ i, y i • l (b i) := by
    calc
      l y = l (b.equivFun.symm y) := by rfl
      _ = _ := by rw [Module.Basis.equivFun_symm_apply,map_sum]; simp only [map_smul]
  unfold columns
  rw [multiply,e,t.sum]
  exact Finset.sum_congr rfl (fun i _ => (t.smul _ _).symm)

theorem present (R E : Type) [CommRing R] [AddCommGroup E] [Module R E] [Module.Finite R E] :
    ∃ n : ℕ, ∃ p : (Fin n → R) →ₗ[R] E, Function.Surjective p := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := E)
  refine ⟨n,Fintype.linearCombination R v,fun y => ?_⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := v) (x := y)).mp
    (by rw [hv]; exact Submodule.mem_top)
  exact ⟨a,by rw [Fintype.linearCombination_apply]; exact ha⟩
end Oka.Grauert.FibreTensor
