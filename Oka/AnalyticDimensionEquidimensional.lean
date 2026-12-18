module

public import Oka.AnalyticDimensionInjection
public import Oka.AnalyticDimensionCut

/-! Pure local dimension and the lower bound on the dimension of every fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}

variable {d n : ℕ}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}

/-- All nonempty germs of this set have dimension exactly `n`. -/
def PureDim (A : Functions X) (E : Set X) (n : ℕ) : Prop :=
  ∀ x ∈ E, localDim A E x = n

theorem PureDim.bounded (u : PureDim A E n) : Bounded A E n :=
  fun x h => (u x h).le

theorem PureDim.le (u : PureDim A E n) (k : E.Nonempty) (b : Bounded A E d) : n ≤ d := by
  obtain ⟨x,hx⟩ := k
  exact Nat.cast_le (α := WithBot ℕ∞) |>.mp ((u x hx).symm.le.trans (b x hx))

theorem PureDim.unique (u : PureDim A E n) (v : PureDim A E d) (k : E.Nonempty) : n = d :=
  le_antisymm (u.le k v.bounded) (v.le k u.bounded)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem PureDim.of_irreducible (a : Atlas A) (h : AnalyticSubset A E)
    (r : Irreducible A E) : ∃ n, PureDim A E n :=
  pure_dimension a h r

theorem PureDim.fibre_lower (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (i : MapsTo f E D)
    (u : PureDim A E (d+n)) (v : Bounded B D d) (hp : p ∈ E) :
    n ≤ localDim A (E ∩ Fiber f (f p)) p := by
  obtain ⟨k,c⟩ := localDim_finite a (show p ∈ E ∩ Fiber f (f p) from ⟨hp,rfl⟩)
  have l := map_bound a b g h e hp i (v _ (i hp)) c.le
  rw [u p hp] at l
  rw [c]
  exact Nat.cast_le.mpr (Nat.le_of_add_le_add_left (Nat.cast_le.mp l))

theorem PureDim.fibre_pure (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (i : MapsTo f E D)
    (u : PureDim A E (d+n)) (v : Bounded B D d) (w : Bounded A (E ∩ Fiber f y) n) :
    PureDim A (E ∩ Fiber f y) n := by
  rintro x ⟨hx,rfl⟩
  exact le_antisymm (w x ⟨hx,rfl⟩) (u.fibre_lower a b g h e i v hx)
end Oka.Grauert.AnalyticDimension
