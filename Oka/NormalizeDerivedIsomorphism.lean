module

public import Oka.NormalizeModificationLocus

/-! Detect local biholomorphy by the degree-zero obstruction and the degree-one images of two-point ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

/-- An intrinsic test in degrees zero and one. The point ideals carry
the reduced analytic structures of the two distinct points. -/
theorem isoNear_iff_stalks (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (l : IsProperMap j) (t : Function.Surjective j) :
    IsoNear u p ↔ Subsingleton (AtPoint.G (cokernel (pullUnit u)) p) ∧
      ∀ y z : Fiber j p, y ≠ z → Subsingleton (AtPoint.G
        (((direct u.ringMap).rightDerived 1).obj (B.vanishingIdeal {y.val,z.val})) p) := by
  have i : DescendsAt u p ↔ Subsingleton (AtPoint.G (cokernel (pullUnit u)) p) := by
    rw [← not_nontrivial_iff_subsingleton,
      ← AtPoint.support_iff (descent_cokernel a c l u).1,failure_support a c l u]
    exact not_not.symm
  rw [isoNear_iff a c u l t,i]
  apply and_congr_right
  intro _
  rw [← not_infinite, Fibres.infinite_iff_stalk u c a l p]
  simp only [not_exists,not_and,not_nontrivial_iff_subsingleton]

theorem IsModification.not_iso_iff (h : IsModification u) (n : NormalAt A p) :
    ¬IsoNear u p ↔ ∃ y z : Fiber j p, y ≠ z ∧ Nontrivial (AtPoint.G
      (((direct u.ringMap).rightDerived 1).obj (B.vanishingIdeal {y.val,z.val})) p) :=
  (not_congr (h.iso_iff_finite n)).trans
    (Fibres.infinite_iff_stalk u h.source h.target h.proper p)
end Oka.Grauert.Normalize
