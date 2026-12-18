module

public import Oka.VariationInterior

/-! On an analytic space with local domains, analytic subsets have clopen interior. Deduce the identity theorem and irreducibility for connected spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {p : Y} {E Z : Set Y}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (d : ∀ p, DomainAt (unthick B) p)

include b d

theorem clopen (a : AnalyticSubset B E) : IsClopen (interior E) := by
  have c : AnalyticSubset B (interior E)ᶜ := by
    rw [← closure_compl,show Eᶜ = univ \ E by ext; simp]
    exact difference b (analytic_univ B) a
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_interior⟩
  intro x hx
  rw [← mem_interior_iff_mem_nhds]
  apply (interior_or (d x) a c ?_).resolve_left hx
  exact Eventually.of_forall fun y =>
    or_iff_not_imp_left.mpr fun h t => h (interior_subset t)

theorem identity [PreconnectedSpace Y] (a : AnalyticSubset B E)
    (h : ∀ᶠ y in 𝓝 p, y ∈ E) : E = univ :=
  eq_univ_of_univ_subset ((clopen b d a).eq_univ
    ⟨p,mem_interior_iff_mem_nhds.mpr h⟩ ▸ interior_subset)

theorem irreducible [ConnectedSpace Y] : Irreducible B univ := by
  refine ⟨univ_nonempty,?_⟩
  intro F G a t h
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  rcases interior_or (d x) a t (Eventually.of_forall (fun y => h (mem_univ y))) with e | e
  · exact Or.inl (identity b d a (mem_interior_iff_mem_nhds.mp e)).ge
  · exact Or.inr (identity b d t (mem_interior_iff_mem_nhds.mp e)).ge
end Oka.Grauert.Variation
