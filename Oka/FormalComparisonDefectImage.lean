module

public import Oka.FormalComparisonDefectRank

/-! When finite dimensional, an obstruction stalk is determined by the image of a single transition between finite-level cokernels. Ordinary kernels of the maps on germs give the identification. -/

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

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem iso_at {k n : ℕ}
    (e : (pointClass u w q c p a b n).ker = (FormalLifts.projection u w q c p).ker)
    (t : (pointArrow u w q c p b k n).range = (pointClass u w q c p a b n).range) :
    Nonempty (G c (obstruction u w q) p ≃ₗ[ℂ] (pointArrow u w q c p b k n).range) := by
  let d := (Submodule.quotEquivOfEq _ _ e.symm).trans
    ((pointClass u w q c p a b n).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ t.symm))
  exact ⟨(localQuotient u w q c p).symm.trans d⟩

def computes (k n : ℕ) : Prop :=
  (pointClass u w q c p a b n).ker = (FormalLifts.projection u w q c p).ker ∧
    (pointArrow u w q c p b k n).range = (pointClass u w q c p a b n).range

include a b hf hM hk hN

theorem eventually_computes :
    FiniteDimensional ℂ (G c (obstruction u w q) p) →
    ∃ r : ℕ, ∀ n ≥ r, ∃ m : ℕ, ∀ k ≥ m, computes u w q c p a b k n := by
  intro hd
  obtain ⟨r,e⟩ := FormalLifts.finite_test u w q c p a b hf hM hk hN hd
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨m,t⟩ := stable u w c p _ a b hk hN (coordinates_closed D b p) n
  refine ⟨m,fun k hk => ⟨?_,t k hk q⟩⟩
  rw [count_ker]
  exact Submodule.ext fun v => (e n hn v).symm.trans
    (ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w q)) v).symm

theorem two_levels (hd : FiniteDimensional ℂ (G c (obstruction u w q) p)) :
    ∃ r : ℕ, ∀ n ≥ r, ∃ m : ℕ, ∀ k ≥ m,
      Nonempty (G c (obstruction u w q) p ≃ₗ[ℂ] (pointArrow u w q c p b k n).range) := by
  obtain ⟨r,e⟩ := eventually_computes u w q c p a b hf hM hk hN hd
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨m,h⟩ := e n hn
  exact ⟨m,fun k hk => iso_at u w q c p a b (h k hk).1 (h k hk).2⟩
end Oka.Grauert.FormalComparison
