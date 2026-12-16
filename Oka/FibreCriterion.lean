module

public import Oka.FibreSeparation
public import Oka.FiniteFibreVanishing
public import Oka.GrauertTheorem
public import Oka.HigherSupport

/-! A fibrewise cohomological characterization of finiteness for proper holomorphic maps. Degree one on two-point ideals suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Fibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {U V : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Relative Remmert
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]


theorem direct_finite (g : Map A B f) (a : Atlas A) (b : Atlas B) (h : IsProperMap f) :
    (push g.ringMap A.unit).IsFiniteType :=
  (coherent_via_iso (zeroth g.ringMap A.unit).symm
    (proper_coherent g a b h a.coherent 0)).1

theorem finite_of_separates (g : Map A B f) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) (hs : Separates A f p) : (Fiber f p).Finite :=
  hs.finite g (direct_finite g a b h)

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem pair_coherent (T : Thickening R A) (a : Atlas A) (x y : X) :
    Coherent R (reducedIdeal T {x,y}) :=
  Layers.restriction T (a.ideal_coherent (a.analytic_finite ((finite_singleton y).insert x)))

theorem vanish_at (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) (hp : (Fiber f p).Finite)
    {M : SheafOfModules.{0} R} (hm : Coherent R M) (q : ℕ) :
    p ∉ moduleSupport (derived u.σ M (q+1)) :=
  vanishes_near_finite u.σ h hp M q (grauert u a b h hm (q+1)).1

theorem finite_iff_pairs (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) (p : Y) :
    (Fiber f p).Finite ↔ ∀ x y : Fiber f p, x ≠ y →
      p ∉ moduleSupport (derived u.σ (reducedIdeal T {x.val,y.val}) 1) := by
  constructor
  · exact fun hp x y _ => vanish_at u a b h hp (pair_coherent T a x y) 0
  · exact fun hz => finite_of_separates g a b h (separates_of_off u.σ T a hz)

theorem finite_iff_vanishing (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) (p : Y) :
    (Fiber f p).Finite ↔ ∀ (M : SheafOfModules.{0} R), Coherent R M → ∀ q : ℕ,
      p ∉ moduleSupport (derived u.σ M (q+1)) := by
  refine ⟨fun hp _ hm q => vanish_at u a b h hp hm q,fun hv => ?_⟩
  exact (finite_iff_pairs u a b h p).mpr fun x y _ => hv _ (pair_coherent T a x y) 0

theorem infinite_iff_pair (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) (p : Y) :
    (Fiber f p).Infinite ↔ ∃ x y : Fiber f p, x ≠ y ∧
      p ∈ moduleSupport (derived u.σ (reducedIdeal T {x.val,y.val}) 1) := by
  rw [Set.Infinite,finite_iff_pairs u a b h]
  push Not
  rfl

theorem infinite_iff_stalk (g : Map A B f) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) (p : Y) :
    (Fiber f p).Infinite ↔ ∃ x y : Fiber f p, x ≠ y ∧
      Nontrivial (AtPoint.G (derived g.ringMap (A.vanishingIdeal {x.val,y.val}) 1) p) := by
  rw [infinite_iff_pair (liftReduced g) a b h]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  exact AtPoint.support_iff (proper_coherent g a b h
    (a.ideal_coherent (a.analytic_finite ((finite_singleton y.val).insert x.val))) 1).1

end Oka.Grauert.Fibres
