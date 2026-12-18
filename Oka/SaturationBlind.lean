module

public import Oka.SaturationSharp

/-! If the higher direct image has infinite support there is one proper countably generated submodule that passes every finite-point test for every class. -/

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

variable (hs : Coherent S (SheafOfModules.unit S))

include a b H hf hM hs

theorem blind (hi : (moduleSupport (Parameter.image u M q)).Infinite) :
    ∃ P : Classes u q M, CountableClasses u q P ∧ (∃ x, x ∉ P) ∧
      ∀ x, ∀ Z : Set Y, Z.Finite → FibreApprox u q c a b P x Z := by
  obtain ⟨Q,g,t,h⟩ := proper_dense D c b H (grauert_on_support u a b hf hM q) hi
  obtain ⟨P,e⟩ := realize u q a b H hf hM Q
  subst Q
  refine ⟨P,(countable_onBase u q P a b H hf hM).mpr g,?_,?_⟩
  · by_contra! l
    apply t
    apply eq_top_iff.mpr
    intro s _
    have r : Function.Surjective (edge u q M) := (leray u q a b H hf hM).surjective
    obtain ⟨x,rfl⟩ := r s
    exact (in_onBase u q a b H hf hM P x).mpr (l x)
  intro x
  exact (finite_tests u q c a b H hf hM P x hs).mpr (h.ge Submodule.mem_top)

theorem all_detection :
    (∀ P : Classes u q M, CountableClasses u q P → FiniteDetection u q c a b P) ↔
      (moduleSupport (Parameter.image u M q)).Finite := by
  constructor
  · intro h
    by_contra e
    obtain ⟨P,g,⟨x,hx⟩,u⟩ := blind u q c a b H hf hM hs e
    exact hx (h P g x (u x))
  intro e P h
  let _ := over u q M
  have i := (classes_noetherian u q c a b H hf hM hs).mpr e
  exact (sharp u q c a b H hf hM P hs h).mpr (i.noetherian P)
end Oka.Grauert.Saturation
