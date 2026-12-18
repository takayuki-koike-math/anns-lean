module

public import Oka.AnalyticSpaceFiniteStalks

/-! Nakayama criterion for surjectivity of the local ring map of a finite analytic morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence ComplexStalk StalkModule
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]

open IsLocalRing

theorem finite_surjection {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] (f : R →+* S) (h : f.Finite)
    (u : ∀ z : S, ∃ a : R, f a - z ∈ Ideal.map f (maximalIdeal R)) :
    Function.Surjective f := by
  let _ := f.toAlgebra
  have _ : Module.Finite R S := h
  refine LinearMap.surjective_of_surjective_comp_mkQ (Algebra.linearMap R S)
    (maximalIdeal R) ((maximalIdeal_le_jacobson ⊥).trans Ideal.jacobson_bot.le) ?_
  intro z
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨a,ha⟩ := u s
  refine ⟨a,?_⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  rw [Ideal.smul_top_eq_map]
  exact ha

theorem onto_of_maximal (f : X ⟶ Y) (h : IsProperMap f.base)
    (e : FiniteOver f.base) (x : X)
    (k : maximalIdeal (X.LocalRing x) ≤
      Ideal.map (f.stalkMap x) (maximalIdeal (Y.LocalRing (f.base x)))) :
    Function.Surjective (f.stalkMap x) := by
  apply finite_surjection _ (finite_stalks f h e x)
  intro z
  refine ⟨Y.scalarAt _ (X.residue x z),k ((maximal_iff x _).mpr ?_)⟩
  rw [map_sub,show f.stalkMap x (Y.scalarAt _ (X.residue x z)) =
    X.scalarAt x (X.residue x z) from f.scalar x _,X.residue_scalar,sub_self]
end Oka.Grauert.AnalyticSpace
