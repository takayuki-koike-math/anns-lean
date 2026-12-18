module

public import Oka.FormalLiftsTests

/-! A global lifting problem admits a test at finitely many points and one finite order exactly when the image has finite codimension. The finite-test codimensions have supremum the true codimension, including the unbounded case. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre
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

include a b H hf hM hk hN hc

theorem global_bound (d : ℕ) :
    FiniteDimensional ℂ (quotientSpace u w q c) ∧ Module.finrank ℂ (quotientSpace u w q c) ≤ d ↔
      ∀ (F : Finset Y) (n : ℕ), globalCount u w q c a b F n ≤ d := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  apply (Tests.bounded _ (global_decreasing u w q c a b) (global_finite u w q c a b hk hN hc)
    (all_tests u w q c a b H hf hM hk hN) d).trans
  exact ⟨fun h F n => h (F,n),fun h i => h i.1 i.2⟩

theorem global_single :
    FiniteDimensional ℂ (quotientSpace u w q c) ↔
      ∃ (F : Finset Y) (n : ℕ), ∀ v : (under N).H q,
        (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
          ∀ y : F, LiftsAt u w q c y.val a b v n := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  apply (Tests.sufficient _ (global_decreasing u w q c a b) (global_finite u w q c a b hk hN hc)
    (all_tests u w q c a b H hf hM hk hN)).trans
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i.1,i.2,fun v => ⟨fun h y =>
      (global_iff u w q c a b H hf hM hk hN v).mp h y.val i.2,
      fun h => e ((global_mem u w q c a b i v).mpr h)⟩⟩
  rintro ⟨F,n,h⟩
  exact ⟨(F,n),fun v hv => (h v).mpr ((global_mem u w q c a b (F,n) v).mp hv)⟩

theorem single_iff :
    (∃ (F : Finset Y) (n : ℕ), ∀ v : (under N).H q,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
        ∀ y : F, LiftsAt u w q c y.val a b v n) ↔ (locus u w q).Finite :=
  (global_single u w q c a b H hf hM hk hN hc).symm.trans
    (finite_iff u w q c a b H hf hM hk hN hc)

theorem many_conditions (h : (locus u w q).Infinite) (d : ℕ) :
    ∃ (F : Finset Y) (n : ℕ), d < globalCount u w q c a b F n := by
  by_contra! he
  exact h ((finite_iff u w q c a b H hf hM hk hN hc).mp
    (((global_bound u w q c a b H hf hM hk hN hc d).mpr he).1))
end Oka.Grauert.FormalLifts
