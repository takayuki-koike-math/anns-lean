module

public import Oka.FibreTensorCopies

/-! A finite set of generators gives a presentation by a sum of cyclic modules killed by I. -/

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

variable (I : Ideal R) (t : ∀ r ∈ I, ∀ y : E, r • y = 0)
variable {n : ℕ}

include t in
theorem equal_actions (r s : R) (h : Ideal.Quotient.mk I r = Ideal.Quotient.mk I s) (y : E) :
    r • y = s • y := by
  apply sub_eq_zero.mp
  rw [← sub_smul]
  exact t _ (Ideal.Quotient.eq.mp h) y

def combine (v : Fin n → E) : (Fin n → R ⧸ I) →ₗ[R] E where
  toFun u := ∑ i, rep I (u i) • v i
  map_add' := by
    intro u w
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    apply equal_actions I t
    rw [map_add,rep_spec,rep_spec,rep_spec]
    rfl
  map_smul' := by
    intro r u
    rw [RingHom.id_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul]
    apply equal_actions I t
    rw [map_mul,rep_spec,rep_spec]
    rfl

theorem combine_mk (v : Fin n → E) (u : Fin n → R) :
    combine I t v (fun i => Ideal.Quotient.mk I (u i)) = ∑ i, u i • v i := by
  change ∑ i, rep I (Ideal.Quotient.mk I (u i)) • v i = _
  exact Finset.sum_congr rfl fun i _ => equal_actions I t _ (u i) (rep_spec I _) (v i)

theorem combine_onto (v : Fin n → E) (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Surjective (combine I t v) := by
  intro x
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := v) (x := x)).mp
    (by rw [hv]; exact Submodule.mem_top)
  exact ⟨_,(combine_mk I t v u).trans hu⟩

include t in
theorem finite_presentation [Module.Finite R E] :
    ∃ (n : ℕ) (v : Fin n → E), Function.Surjective (combine I t v) := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := E)
  exact ⟨n,v,combine_onto I t v hv⟩
end Oka.Grauert.FibreTensor
