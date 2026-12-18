module

public import Oka.LocalBaseExceptional

/-! The obstruction locus for simultaneous base change from a given degree onwards. It is independent of the particular regular parameters. -/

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

theorem tail :
    p ∉ exceptional u M q ↔ ∀ i, q ≤ i →
      Function.Bijective (LocalAdic.change u M i c p P a hp 1) := by
  rw [outside]
  constructor
  · intro t i hi
    exact of_free u M i c p P a b hf hM d hp r k (fun j hj _ => t j (hi.trans_lt hj))
  · intro t i hi
    exact of_adjacent u M i c p P a b hf hM hp (of_flat u M c p P hf hM d r k)
      (t i hi.le).2 (fun j e => (t j (by omega)).2)

theorem tail_onto :
    p ∉ exceptional u M q ↔ ∀ i, q ≤ i →
      Function.Surjective (LocalAdic.change u M i c p P a hp 1) :=
  (tail u M q c p P a b hf hM d hp r k).trans
    ⟨fun h i hi => (h i hi).2,fun h i hi => base_change u M i c p P a b hf hM d hp r k (h i hi)⟩

theorem simultaneous :
    p ∉ ImageRank.singular u M ↔ ∀ i,
      Function.Bijective (LocalAdic.change u M i c p P a hp 1) :=
  (ImageRank.outside u M p).trans
    ((LocalBase.all_degrees u M c p P a b hf hM d hp r k).trans
      ⟨fun h i => base_change u M i c p P a b hf hM d hp r k (h i),
       fun h i => (h i).2⟩)

include c hp in
theorem zeroth_locus : p ∈ exceptional u M 0 ↔ p ∈ ImageRank.singular u M := by
  apply not_iff_not.mp
  rw [tail u M 0 c p P a b hf hM d hp r k,simultaneous u M c p P a b hf hM d hp r k]
  exact ⟨fun h i => h i (Nat.zero_le i),fun h i _ => h i⟩

theorem failure :
    p ∈ exceptional u M q ↔ ∃ i ≥ q,
      ¬ Function.Surjective (LocalAdic.change u M i c p P a hp 1) := by
  rw [← not_not (a := p ∈ exceptional u M q),tail_onto u M q c p P a b hf hM d hp r k]
  push Not
  rfl
end Oka.Grauert.LocalBase
