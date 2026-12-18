module

public import Oka.LocalEstimates
public import Oka.LocalFibreFunctions

/-! A single deeper neighbourhood tests extension to every order, uniformly in the cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)


def liftable (n : ℕ) : Submodule ℂ ↥(cohomology u M q c p P n) :=
  LinearMap.range ((LinearMap.proj n).comp (Tower.limit (transition u M q c p P)).subtype)

omit [T2Space X] [T1Space Y] in
theorem liftable_le (k n : ℕ) :
    liftable u M q c p P n ≤ (transition u M q c p P k n).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,x.property k n⟩

theorem extend (n : ℕ) :
    (specialize u M q c p P a hp n).range ≤ liftable u M q c p P n := by
  rintro _ ⟨x,rfl⟩
  exact ⟨onFibre u M q c p P a hp (toCompletion u M q c p I x),onFibre_into u M q c p P a hp x n⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
include a hp b hf hM

theorem finite_test (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ q : ℕ,
      (transition u M q c p P k n).range = liftable u M q c p P n ∧
      liftable u M q c p P n = (specialize u M q c p P a hp n).range := by
  obtain ⟨r,h⟩ := estimates u M c p P a hp b hf hM n
  refine ⟨r,fun k hk q => ?_⟩
  have e := (h k hk q).2
  have iv := liftable_le u M q c p P k n
  have t := extend u M q c p P a hp n
  exact ⟨le_antisymm (e.le.trans t) iv,le_antisymm (iv.trans e.le) t⟩

theorem all_orders (n : ℕ) (x : cohomology u M q c p P n) :
    (∃ v : compatible u M q c p P, v.val n = x) ↔
    ∃ w : E u q c p M, specialize u M q c p P a hp n w = x := by
  obtain ⟨r,h⟩ := finite_test u M c p P a hp b hf hM n
  exact Submodule.ext_iff.mp (h r le_rfl q).2 x

theorem finite_extension (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ (q : ℕ) (x : cohomology u M q c p P n),
      (∃ v, transition u M q c p P k n v = x) ↔ ∃ v : compatible u M q c p P, v.val n = x := by
  obtain ⟨r,h⟩ := finite_test u M c p P a hp b hf hM n
  exact ⟨r,fun k hk q x => Submodule.ext_iff.mp (h k hk q).1 x⟩

end Oka.Grauert.LocalAdic
