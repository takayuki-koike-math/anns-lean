module

public import Oka.SaturationClassGenerators

/-! Finite subsets of the base detect membership in a countably generated module of cohomology classes exactly when that module is finitely generated. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts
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

variable (P : Classes u q M) (hs : Coherent S (SheafOfModules.unit S))

def FiniteDetection := ∀ x : (under M).H q,
  (∀ Z : Set Y, Z.Finite → FibreApprox u q c a b P x Z) → x ∈ P

include H hf hM hs

theorem detection_iff : FiniteDetection u q c a b P ↔ Saturated (onBase u q P) := by
  constructor
  · intro h
    refine le_antisymm ?_ (unit _)
    intro s t
    have r : Function.Surjective (edge u q M) := (leray u q a b H hf hM).surjective
    obtain ⟨x,rfl⟩ := r s
    exact (in_onBase u q a b H hf hM P x).mpr
      (h x ((finite_tests u q c a b H hf hM P x hs).mpr t))
  intro h x t
  apply (in_onBase u q a b H hf hM P x).mp
  exact (show saturate (onBase u q P) = _ from h).le
    ((finite_tests u q c a b H hf hM P x hs).mp t)

theorem sharp (e : CountableClasses u q P) :
    let _ := over u q M
    FiniteDetection u q c a b P ↔ P.FG := by
  let _ := over u q M
  exact (detection_iff u q c a b H hf hM P hs).trans
    ((countable_iff D c _ b (grauert_on_support u a b hf hM q) H hs
      ((countable_onBase u q P a b H hf hM).mp e)).trans
      (finite_onBase u q P a b H hf hM))
end Oka.Grauert.Saturation
