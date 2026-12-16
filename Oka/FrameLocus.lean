module

public import Oka.GeneratorLocus

/-! The failure of a fixed tuple to be a basis is locally defined by analytic equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


def fails (s : I → Sec M U) : Set Y :=
  {p | ∃ hp : p ∈ U, ¬ Function.Bijective (combine c s hp)}

theorem fails_iff (ht : Relators s i t) (hp : p ∈ V) :
    p ∈ fails c s ↔
      p ∈ missing c s ∪ (⋃ j, ⋃ k, coefficientSupport (t j k)) := by
  simp only [fails,missing,coefficientSupport,Set.mem_ofPred_eq,mem_union,mem_iUnion]
  constructor
  · rintro ⟨hu,h⟩
    by_cases he : Function.Surjective (combine c s hu)
    · right
      by_contra! hz
      refine h ⟨?_,he⟩
      rw [injective_iff_map_eq_zero]
      intro z e
      obtain ⟨w,hw⟩ := decompose c ht hp z e
      funext u
      rw [← hw u,Pi.zero_apply]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hz l u hp)
    exact Or.inl ⟨hu,he⟩
  · rintro (⟨hu,h⟩|⟨j,k,hv,h⟩)
    · exact ⟨hu,fun he => h he.surjective⟩
    refine ⟨i hp,fun he => h ?_⟩
    exact congrFun (he.injective ((row_zero c ht hp j).trans (map_zero _).symm)) k

include D b in
theorem fails_equations (hS : Coherent S (SheafOfModules.unit S)) (hM : Coherent S M)
    (s : I → Sec M U) {v : J → Sec M U} (hv : Generates M v) (hp : p ∈ U) :
    EquationsAt B (fails c s) p := by
  obtain ⟨V,i,hv',L,fL,t,ht⟩ := relators hM s hp
  have e := missing_equations D c b hM s hv hp
  have k : EquationsAt B (⋃ j, ⋃ u, coefficientSupport (t j u)) p :=
    EquationsAt.finite_union fun j => EquationsAt.finite_union fun u =>
      coefficient_equations D c b hS (t j u) hv'
  apply (e.union k).congr
  filter_upwards [V.isOpen.mem_nhds hv'] with y hy
  exact (fails_iff c ht hy).symm

end Oka.Grauert.LocalRank
