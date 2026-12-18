module

public import Oka.NullPoint
public import Oka.JetInterpolationStrong

/-! Interpolation with only the geometric point condition on the local fibre equations. -/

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

include a b H hf hM d hp

theorem closed_families (v : ∀ y : F, compatible u M q c y.val (P y)) :
    ∃ x : (under M).H q, ∀ y : F,
      specialize u M q c y.val (P y) a (hp y) (n y) (Exceptional.sectionGerm u q c M y.val x) =
        (v y).val (n y) :=
  families u q c a b H hf hM d J (fun y => Nullstellensatz.closed D b (P y) (hp y)) P hp n v

include hk hN

theorem closed_solve (hv : ∀ y, Vanishes (openThick D (P y).U) (P y).list (P y).x) (s : (under N).H q)
    (v : ∀ y : F, compatible u M q c y.val (P y))
    (h : ∀ y, system u w q c y.val (P y) (v y) = target u q c a J P hp N s y)
    (o : ∀ y ∉ F, ∀ j, LiftsAt u w q c y a b s j) :
    ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = s ∧ ∀ y : F,
      (target u q c a J P hp M x y).val (n y) = (v y).val (n y) :=
  solve u w q c a b H hf hM hk hN d J (fun y => Nullstellensatz.closed D b (P y) (hp y)) P hp n
    (fun y => ne_top_of_le_ne_top (maximal_ne_top y.val D b) (((P y).vanishes_iff D).mp (hv y))) s v h o

theorem closed_strong :
    ∃ r : F → ℕ, n ≤ r ∧ ∀ k ≥ r, ∀ q, ∀ le : n ≤ k, ∀ s : (under N).H q,
      (∃ t, Sheaf.H.map (Canonical.mapAb w) q t = s) →
      ∀ z : ∀ y : F, cohomology u M q c y.val (P y) (k y),
      (∀ y, level u w q c y.val (P y) (k y) (z y) = (target u q c a J P hp N s y).val (k y)) →
      ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = s ∧ ∀ y : F,
        (target u q c a J P hp M x y).val (n y) =
          lower u M q c y.val (P y) (le y) (z y) :=
  strong u w c a b H hf hM hk hN d J (fun y => Nullstellensatz.closed D b (P y) (hp y)) P hp n
end Oka.Grauert.JetInterpolation
