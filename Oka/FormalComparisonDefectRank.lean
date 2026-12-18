module

public import Oka.FormalComparisonDefectEquiv

/-! At a fixed order, the number of independent tests on germs is the stable rank of a transition between two finite-level cokernels. The stabilizing index is simultaneous in q. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hc : (D.map ⊤).comp c = b.scalars)

abbrev pointArrow (k n : ℕ) :=
  defectArrows u w q c p (coordinates D b p) k n

abbrev pointClass (n : ℕ) :=
  classOf u w q c p (coordinates D b p) a (coordinates_closed D b p) n

abbrev rank (k n : ℕ) := Module.finrank ℂ (pointArrow u w q c p b k n).range

section
omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem count_ker (n : ℕ) :
    (pointClass u w q c p a b n).ker = pointKernel u w q c p a b n :=
  Submodule.ext (fun v => class_zero u w q c p _ a (coordinates_closed D b p) n v)

theorem class_rank (n : ℕ) :
    pointCount u w q c p a b n = Module.finrank ℂ (pointClass u w q c p a b n).range := by
  unfold pointCount Tests.count
  rw [← count_ker]
  exact (pointClass u w q c p a b n).quotKerEquivRange.finrank_eq
end

include a b hk hN
theorem rank_eventually (n : ℕ) :
    ∃ r, ∀ k ≥ r, ∀ j,
      rank u w j c p b k n = pointCount u w j c p a b n := by
  obtain ⟨r,e⟩ := stable u w c p _ a b hk hN (coordinates_closed D b p) n
  refine ⟨r,fun k h j => ?_⟩
  rw [class_rank,rank,pointArrow,e k h j]

include hf hM hc

theorem test_bound (d : ℕ) :
    FiniteDimensional ℂ (G c (obstruction u w q) p) ∧ size u w q c p ≤ d ↔
    ∀ n, ∃ r, ∀ k ≥ r, rank u w q c p b k n ≤ d := by
  rw [point_bound u w q c p a b hf hM hk hN hc d]
  apply forall_congr'
  intro n
  obtain ⟨r,e⟩ := rank_eventually u w c p a b hk hN n
  refine ⟨fun h => ⟨r,fun k hk => (e k hk q).trans_le h⟩,fun ⟨j,hj⟩ => ?_⟩
  rw [← e (max r j) (le_max_left _ _) q]
  exact hj _ (le_max_right _ _)
end Oka.Grauert.FormalComparison
