module

public import Oka.FlatRowEquations

/-! The equational criterion for flatness, using one fixed matrix of generators for the scalar relations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {n m : ℕ} {b : Fin n → R} {a : Fin m → Fin n → R}
variable {E : Type} [AddCommGroup E] [Module R E]

theorem Equational.relation (h : Equational R b a) (j : Fin m) :
    ∑ i, b i * a j i = 0 := by
  apply (h (a j)).mpr
  refine ⟨Pi.single j 1,fun i => ?_⟩
  simp [Pi.single_apply]

theorem Equational.trivial (r : Equational R b a) (h : Equational E b a)
    {x : Fin n → E} (hx : ∑ i, b i • x i = 0) :
    Module.IsTrivialRelation b x := by
  obtain ⟨y,hy⟩ := (h x).mp hx
  exact ⟨m,fun i j => a j i,y,hy,r.relation⟩

theorem Equational.flat (h : Equational R b a) (E : Type) [AddCommGroup E] [Module R E]
    [Module.Flat R E] : Equational E b a := by
  intro x
  constructor
  · intro e
    obtain ⟨k,z,y,hx,hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero e
    choose u hu using fun j => (h (fun i => z i j)).mp (hz j)
    refine ⟨fun t => ∑ j, u j t • y j,fun i => ?_⟩
    rw [hx]
    simp only [hu,smul_eq_mul,Finset.smul_sum,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
  · rintro ⟨y,hy⟩
    exact Module.sum_smul_eq_zero_of_isTrivialRelation (f := b) (x := x)
      ⟨m,fun i j => a j i,y,hy,h.relation⟩
end Oka.Grauert.Perfect
