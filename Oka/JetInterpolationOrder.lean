module

public import Oka.JetInterpolationStrong
public import Oka.JetInterpolationThreshold
public import Oka.FormalLiftsSupport

/-! A closed discrete set containing the obstruction supports gives finite tests at each point. Orders may be unbounded on the set while being independent of the cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts FormalComparison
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
variable {F : Set Y} (d : Remmert.Isolated F)
variable (J : ∀ y : F, Ideal (stalk S y.val)) (hJ : ∀ y, Locality.AtPoint D y.val (J y))
variable (P : ∀ y, Equations S y.val (J y)) (hp : ∀ y, (P y).closedAt D)
variable (n : F → ℕ)
variable (hc : (D.map ⊤).comp c = b.scalars)

variable {Q : ℕ → Prop} (i : ∀ j, Q j → locus u w j ⊆ F)
include a b H hf hM hk hN hc d i

theorem discrete_test :
    ∃ r : F → ℕ, ∀ k ≥ r, ∀ j, Q j → ∀ s : (under N).H j,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) j x = s) ↔
        ∀ y : F, LiftsAt u w j c y.val a b s (k y) := by
  choose r hr using fun y : F => all_degrees u w c y.val a b hf hM hk hN hc i d
  refine ⟨r,fun k h j hj s => ⟨fun e y =>
    (global_iff u w j c a b H hf hM hk hN s).mp e y.val (k y),fun e => ?_⟩⟩
  apply (global_germs u w j c a b H hf hM hk hN s).mpr
  intro y
  by_cases hy : y ∈ F
  · exact (hr ⟨y,hy⟩ _ (h ⟨y,hy⟩) j hj _).mpr (e ⟨y,hy⟩)
  exact off u w j c y (fun t => hy (i j hj t)) _
end Oka.Grauert.JetInterpolation
