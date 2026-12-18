module

public import Oka.LocalBaseTail

/-! A single finite neighbourhood and a finite degree window test every tail of the comparison maps at once. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (P : Equations S p (maximal D p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (hp : P.closedAt D)
variable (r : RegularSystem P) (k : FlatAlong u M p d)

include a b hf hM r k hp

theorem finite_window :
    ∃ m N : ℕ, ∀ j ≥ N, ∀ q : ℕ, p ∉ exceptional u M q ↔
      ∀ i, q ≤ i → i < m → Function.Surjective (transition u M i c p P j 1) := by
  obtain ⟨V,m,hpV,e⟩ := ImageRank.finite_window u M p a b hf hM
  obtain ⟨N,t⟩ := finite_order u M c p P a b hf hM d hp r k le_rfl
  refine ⟨m,N,fun j hj q => ?_⟩
  rw [tail u M q c p P a b hf hM d hp r k]
  refine ⟨fun h i hi _ => (t j hj i).mp (h i hi),fun h i hi => ?_⟩
  rcases lt_or_ge i m with h'|h'
  · exact (t j hj i).mpr (h i hi h')
  · exact of_free u M i c p P a b hf hM d hp r k
      (fun l hl _ => ⟨0,e p hpV l (h'.trans hl.le)⟩)

theorem finite_adjacent :
    ∃ N : ℕ, ∀ j ≥ N, ∀ i : ℕ, Function.Surjective (transition u M (i+1) c p P j 1) →
      ((∃ n, LocalRank.FreeNear (Parameter.image u M (i+1)) p n) ↔
        Function.Surjective (transition u M i c p P j 1)) := by
  obtain ⟨N,t⟩ := finite_order u M c p P a b hf hM d hp r k le_rfl
  exact ⟨N,fun j hj i h =>
    (adjacent_iff u M i c p P a b hf hM hp (of_flat u M c p P hf hM d r k)
      r ((t j hj _).mpr h).2).trans (t j hj i)⟩

theorem finite_rank (hc : (D.map ⊤).comp c = b.scalars) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ i : ℕ, Function.Surjective (transition u M i c p P j 1) →
      (∀ l, i = l+1 → Function.Surjective (transition u M l c p P j 1)) →
      LocalRank.FreeNear (Parameter.image u M i) p
        (Module.finrank ℂ (cohomology u M i c p P 1)) := by
  obtain ⟨N,t⟩ := finite_order u M c p P a b hf hM d hp r k le_rfl
  exact ⟨N,fun j hj i h s =>
    rank u M i c p P a b hf hM d hp r k hc ((t j hj i).mpr h).2
      (fun l e => ((t j hj l).mpr (s l e)).2)⟩
end Oka.Grauert.LocalBase
