module

public import Oka.LocalBaseFree

/-! Cohomology and base change at an arbitrary point admitting local regular parameters. No global equations on the base are required. -/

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

include a b hf hM r k

theorem base_change (t : Function.Surjective (LocalAdic.change u M q c p P a hp 1)) :
    Function.Bijective (LocalAdic.change u M q c p P a hp 1) :=
  (flat_change u M q c p P a b hf hM d hp r k le_rfl).mpr t

theorem locally_free_iff
    (t : Function.Surjective (LocalAdic.change u M (q+1) c p P a hp 1)) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M (q+1)) p n) ↔
      Function.Surjective (LocalAdic.change u M q c p P a hp 1) :=
  (adjacent_iff u M q c p P a b hf hM hp (of_flat u M c p P hf hM d r k) r t).trans
    (flat_change u M q c p P a b hf hM d hp r k le_rfl)

theorem all_degrees :
    (∀ i, ∃ n, LocalRank.FreeNear (Parameter.image u M i) p n) ↔
      ∀ i, Function.Surjective (LocalAdic.change u M i c p P a hp 1) :=
  ⟨fun h i => (of_free u M i c p P a b hf hM d hp r k (fun j _ _ => h j)).2,
    fun h i => of_adjacent u M i c p P a b hf hM hp
      (of_flat u M c p P hf hM d r k) (h i) (fun j _ => h j)⟩

theorem dimension (t : Function.Surjective (LocalAdic.change u M q c p P a hp 1)) :
    Module.finrank ℂ (cohomology u M q c p P 1) =
      LocalRank.size D c (Parameter.image u M q) p :=
  (LinearEquiv.ofBijective _ (base_change u M q c p P a b hf hM d hp r k t)).finrank_eq.symm

theorem rank (hc : (D.map ⊤).comp c = b.scalars)
    (t : Function.Surjective (LocalAdic.change u M q c p P a hp 1))
    (s : ∀ i, q = i+1 → Function.Surjective (LocalAdic.change u M i c p P a hp 1)) :
    LocalRank.FreeNear (Parameter.image u M q) p
      (Module.finrank ℂ (cohomology u M q c p P 1)) := by
  rw [dimension u M q c p P a b hf hM d hp r k t]
  obtain ⟨n,hn⟩ := of_adjacent u M q c p P a b hf hM hp
    (of_flat u M c p P hf hM d r k) t s
  rwa [LocalRank.size_of_near D c _ p b hc hn]
end Oka.Grauert.LocalBase
