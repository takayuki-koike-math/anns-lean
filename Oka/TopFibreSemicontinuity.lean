module

public import Oka.TopFibreLength

/-! Analytic jumps, semicontinuity and the constant dimension criterion for top cohomology, without flatness of the given sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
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

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension LocalRank LocalAdic
variable (hc : (D.map ⊤).comp c = b.scalars)


include a b hf hM hc

theorem threshold (r : ℕ) :
    ∃ Z : Set Y, AnalyticSubset B Z ∧ ∀ y, relative M y a hf ≤ q →
      (y ∈ Z ↔ r ≤ first u M q c b y) := by
  refine ⟨_,LocalRank.analytic D c _ b hc (grauert_on_support u a b hf hM q) r,?_⟩
  intro y hy
  rw [first_eq u M q c y a b hf hM hy]
  rfl

theorem upper (h : relative M p a hf ≤ q) :
    ∀ᶠ y in 𝓝 p, relative M y a hf ≤ q → first u M q c b y ≤ first u M q c b p := by
  filter_upwards [LocalRank.upper D c _ b hc (grauert_on_support u a b hf hM q) p] with y he hy
  rw [first_eq u M q c y a b hf hM hy,first_eq u M q c p a b hf hM h]
  exact he

theorem constant_iff (hD : ∀ V, Function.Injective (D.map V))
    (hd : ∀ᶠ y in 𝓝 p, relative M y a hf ≤ q) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, first u M q c b y = r) ↔ FreeNear (Parameter.image u M q) p r := by
  rw [← LocalRank.constant_iff D c _ p b hc hD (grauert_on_support u a b hf hM q).1 r]
  apply Filter.eventually_congr
  filter_upwards [hd] with y hy
  rw [first_eq u M q c y a b hf hM hy]

variable (hd : ∀ y, relative M y a hf ≤ q)
include hd

omit hc in
theorem first_fun : first u M q c b = size D c (Parameter.image u M q) :=
  funext fun y => first_eq u M q c y a b hf hM (hd y)

theorem jumps (r : ℕ) : AnalyticSubset B {y | r ≤ first u M q c b y} := by
  rw [first_fun u M q c a b hf hM hd]
  exact LocalRank.analytic D c _ b hc (grauert_on_support u a b hf hM q) r

theorem semicontinuity : UpperSemicontinuous (first u M q c b) := by
  rw [first_fun u M q c a b hf hM hd]
  exact LocalRank.semicontinuity D c _ b hc (grauert_on_support u a b hf hM q)

end Oka.Grauert.TopFibre
