module

public import Oka.ExceptionalLevel

/-! Uniform orders for a finite set of fibres, simultaneously in every positive cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

variable (s : ∀ j : ℕ, 0 < j → moduleSupport (Parameter.image u M j) ⊆ E)

theorem uniform {I : Type} [Finite I] {P : I → ℕ → Prop}
    (h : ∀ i : I, ∃ r : ℕ, ∀ n ≥ r, P i n) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ i, P i n := by
  choose t ht using h
  obtain ⟨r,hr⟩ := Finite.bddAbove_range t
  exact ⟨r,fun n hn i => ht i n ((hr (mem_range_self i)).trans hn)⟩

include a b hf hM

theorem common_range (he : E.Finite) (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ p : E, ∀ j : ℕ,
      (restriction u j c b M p.val k n).range = (LocalAdic.toLevel u M j c p.val a b n).range := by
  have := he.to_subtype
  apply uniform
  exact fun p => eventual_range u c a b hf hM p.val n

include hc

include i in
theorem common_level (he : E.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ p : E, Function.Injective (LocalAdic.toLevel u M q c p.val a b n) := by
  have := he.to_subtype
  apply uniform
  intro p
  exact eventual_injective u q c a b hf hM
    (finite_germ u q c a b hf hM hc i (Leray.isolated_of he.isClosed he.isDiscrete) p.val)

include s

include d in
theorem all_degrees (p : Y) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ j : ℕ, 0 < j → Function.Injective (LocalAdic.toLevel u M j c p a b n) := by
  obtain ⟨V,m,hp,hm⟩ := grauert_support_vanishing u a b hf p
  have hc' (j : Fin m) : ∃ r : ℕ, ∀ n ≥ r, 0 < j.val →
      Function.Injective (LocalAdic.toLevel u M j.val c p a b n) := by
    by_cases hj : 0 < j.val
    · obtain ⟨r,e⟩ := eventual_injective u j.val c a b hf hM
        (finite_germ u j.val c a b hf hM hc (s j.val hj) d p)
      exact ⟨r,fun n hn _ => e n hn⟩
    exact ⟨0,fun _ _ e => (hj e).elim⟩
  obtain ⟨r,hr⟩ := uniform (P := fun j : Fin m => fun n => 0 < j.val →
    Function.Injective (LocalAdic.toLevel u M j.val c p a b n)) hc'
  refine ⟨r,fun n hn j hj => ?_⟩
  by_cases k : j < m
  · exact hr n hn ⟨j,k⟩ hj
  have ht : p ∉ moduleSupport (Parameter.image u M j) :=
    fun t => t ⟨V,hp,hm Subset.rfl hM j (le_of_not_gt k)⟩
  exact fun x y _ => (germ_zero c ht x).trans (germ_zero c ht y).symm

theorem uniform_order (he : E.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ p : E, ∀ j : ℕ, 0 < j →
      Function.Injective (LocalAdic.toLevel u M j c p.val a b n) := by
  have := he.to_subtype
  apply uniform
  exact fun p => all_degrees u c a b hf hM hc (Leray.isolated_of he.isClosed he.isDiscrete) s p.val
end Oka.Grauert.Exceptional
