module

public import Oka.JetInterpolationFormal
public import Oka.FormalComparisonPrescribe

/-! Jet interpolation for cohomology classes on a space proper over a Stein base, also with an equation to satisfy on cohomology. -/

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

include a b H hf hM d hJ

theorem classes (v : ∀ y : F, completion u M q c y.val (J y)) :
    ∃ x : (under M).H q, ∀ y : F, Represents D c y.val (J y) (Parameter.image u M q)
      (v y) (n y) (Exceptional.sectionGerm u q c M y.val x) := by
  obtain ⟨s,hs⟩ := formal D c d b (grauert_on_support u a b hf hM q) H J hJ n v
  obtain ⟨x,rfl⟩ := (Leray.bijective q u a b H hf hM).surjective s
  exact ⟨x,hs⟩

include hp in
theorem families (v : ∀ y : F, compatible u M q c y.val (P y)) :
    ∃ x : (under M).H q, ∀ y : F,
      specialize u M q c y.val (P y) a (hp y) (n y) (Exceptional.sectionGerm u q c M y.val x) =
        (v y).val (n y) := by
  let z (y : F) := (fibreEquiv u M q c y.val (P y) a b hf hM (hp y)).symm (v y)
  have hz (y : F) : onFibre u M q c y.val (P y) a (hp y) (z y) = v y :=
    (fibreEquiv u M q c y.val (P y) a b hf hM (hp y)).apply_symm_apply _
  obtain ⟨x,hx⟩ := classes u q c a b H hf hM d J hJ n z
  exact ⟨x,fun y => (on_rep u M q c y.val (P y) a (hp y) (hx y)).symm.trans
    (congrArg (fun t : compatible u M q c y.val (P y) => t.val (n y)) (hz y))⟩

include hk hN

theorem equation_classes (s : (under N).H q) (hs : ∃ t, Sheaf.H.map (Canonical.mapAb w) q t = s)
    (v : ∀ y : F, completion u M q c y.val (J y))
    (h : ∀ y, onMap u w q c y.val (J y) (v y) = toCompletion u N q c y.val (J y)
      (Exceptional.sectionGerm u q c N y.val s)) :
    ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = s ∧ ∀ y : F,
      Represents D c y.val (J y) (Parameter.image u M q) (v y) (n y)
        (Exceptional.sectionGerm u q c M y.val x) := by
  have hs' : ∃ t, action (derivedMap u w q) ⊤ t = Leray.edge u.σ N q s := by
    obtain ⟨t,rfl⟩ := hs
    exact ⟨_,Leray.natural u.σ q w t⟩
  obtain ⟨t,ht,he⟩ := formal_solution D c d b (grauert_on_support u a b hf hM q)
    (grauert_on_support u a b hk hN q) (derivedMap u w q) H J hJ _ hs' n v h
  obtain ⟨x,rfl⟩ := (Leray.bijective q u a b H hf hM).surjective t
  exact ⟨x,(Leray.bijective q u a b H hk hN).injective
    ((Leray.natural u.σ q w x).symm.trans ht),he⟩
end Oka.Grauert.JetInterpolation

