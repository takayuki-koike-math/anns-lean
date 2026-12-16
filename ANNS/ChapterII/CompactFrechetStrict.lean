module

public import ANNS.ChapterII.CompactFrechetLimit

/-! # II.3.118. Universal property and strict countable LF presentation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


/-- Concrete strict countable LF presentation as in ANNS Chapter I, p. 62.
The injections identify the algebraic direct limit with E. The last two
fields specify the final locally convex topology by its universal property. -/
structure StrictPresentation (E : Type u) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] where
  stage : ℕ → Type u
  [groups : ∀ i, AddCommGroup (stage i)]
  [modules : ∀ i, Module ℂ (stage i)]
  [structures : ∀ i, UniformSpace (stage i)]
  frechet : ∀ i, Frechet (stage i)
  step : ∀ i, stage i →ₗ[ℂ] stage (i+1)
  strict : ∀ i, Topology.IsClosedEmbedding (step i)
  embed : ∀ i, stage i →ₗ[ℂ] E
  injective : ∀ i, Function.Injective (embed i)
  compatible : ∀ i x, embed (i+1) (step i x) = embed i x
  exhausts : ∀ x, ∃ i y, embed i y = x
  continuous : ∀ i, Continuous (embed i)
  final : ∀ {B : Type u} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] (f : E →ₗ[ℂ] B),
    Continuous f ↔ ∀ i, Continuous (f.comp (embed i))

namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)

instance directed : DirectedSystem (term P n) (transition P h n · · ·) where
  map_self {_} x := transition_id P h n _ x
  map_map {_ _ _} a b x := transition_comp P h n _ _ _ a b x

theorem eventually_zero (i : ℕ) (x : term P n i) :
    leg P h n i x = 0 ↔ ∃ j hij, transition P h n i j hij x = 0 := by
  constructor
  · exact Module.DirectLimit.of.zero_exact (G := term P n) (f := transition P h n)
  · rintro ⟨j,hij,hx⟩
    rw [← leg_transition P h n i j hij,hx,map_zero]

def step (i : ℕ) : term P n i →ₗ[ℂ] term P n (i+1) :=
  transition P h n i (i+1) (Nat.le_succ i)

theorem step_continuous (i : ℕ) : Continuous (step P h n i) :=
  transition_continuous P h n _ _ (Nat.le_succ i)

theorem leg_step (i : ℕ) (x : term P n i) :
    leg P h n (i+1) (step P h n i x) = leg P h n i x :=
  leg_transition P h n i (i+1) (Nat.le_succ i) x

theorem term_frechet (hf : ∀ m, FrechetIntersections F (P m).family)
    (ht : ∀ m, T2Space (term P n m)) (m : ℕ) :
    letI := ANNS.Frechet.quotientUniformity (Bc F (P m).family n)
    Frechet (term P n m) := by
  have := (P m).finite
  exact quotient_frechet F _ (hf m) n (ht m)

def Strict := ∀ i, Topology.IsClosedEmbedding (step P h n i)

theorem transition_injective (hs : Strict P h n) (i j : ℕ) (hij : i ≤ j) :
    Function.Injective (transition P h n i j hij) := by
  induction j, hij using Nat.le_induction with
  | base =>
    intro x y he
    rwa [transition_id,transition_id] at he
  | succ j hij ih =>
    intro x y he
    apply ih
    apply (hs j).injective
    exact (transition_comp P h n i j (j+1) hij (Nat.le_succ j) x).trans
      (he.trans (transition_comp P h n i j (j+1) hij (Nat.le_succ j) y).symm)

theorem leg_injective (hs : Strict P h n) (i : ℕ) : Function.Injective (leg P h n i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨j,hij,e⟩ := (eventually_zero P h n i x).mp hx
  exact transition_injective P h n hs i j hij (e.trans (map_zero _).symm)

def strict_countable_LF (hf : ∀ m, FrechetIntersections F (P m).family)
    (ht : ∀ m, T2Space (term P n m)) (hs : Strict P h n) :
    StrictPresentation (Limit P h n) where
  stage := term P n
  groups := fun _ ↦ inferInstance
  modules := fun _ ↦ inferInstance
  structures := fun i ↦ ANNS.Frechet.quotientUniformity (Bc F (P i).family n)
  frechet := term_frechet P n hf ht
  step := step P h n
  strict := hs
  embed := leg P h n
  injective := leg_injective P h n hs
  compatible := leg_step P h n
  exhausts := exists_rep P h n
  continuous := continuous_leg P h n
  final := final_topology P h n

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
