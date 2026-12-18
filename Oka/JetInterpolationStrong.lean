module

public import Oka.JetInterpolationActual

/-! High finite stages suffice for simultaneous approximation of solutions, uniformly in the degree and in the solvable right hand side. -/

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

include a b H hf hM hk hN d hJ hp

theorem strong :
    ∃ r : F → ℕ, n ≤ r ∧ ∀ k ≥ r, ∀ q, ∀ le : n ≤ k, ∀ s : (under N).H q,
      (∃ t, Sheaf.H.map (Canonical.mapAb w) q t = s) →
      ∀ z : ∀ y : F, cohomology u M q c y.val (P y) (k y),
      (∀ y, level u w q c y.val (P y) (k y) (z y) = (target u q c a J P hp N s y).val (k y)) →
      ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = s ∧ ∀ y : F,
        (target u q c a J P hp M x y).val (n y) =
          lower u M q c y.val (P y) (le y) (z y) := by
  choose r hr e using fun y : F =>
    FormalComparison.strong u w c y.val (P y) a b hf hM hk hN (hp y) (n y)
  refine ⟨r,hr,?_⟩
  intro k h q le s hs z hz
  have i := (global_germs u w q c a b H hf hM hk hN s).mp hs
  have t (y : F) := e y (k y) (h y) q (le y) _ (i y.val) (z y)
    ((hz y).trans (onFibre_into u N q c y.val (P y) a (hp y) _ (k y)))
  choose v hv hv' using t
  let l (y : F) := onFibre u M q c y.val (P y) a (hp y) (toCompletion u M q c y.val (J y) (v y))
  have hl (y : F) : system u w q c y.val (P y) (l y) = target u q c a J P hp N s y := by
    unfold l
    rw [formal_into,hv]
  obtain ⟨x,hx,hv⟩ := solution_families u w q c a b H hf hM hk hN d J hJ P hp n s hs l hl
  exact ⟨x,hx,fun y => (hv y).trans
    ((onFibre_into u M q c y.val (P y) a (hp y) _ (n y)).trans (hv' y))⟩
end Oka.Grauert.JetInterpolation
