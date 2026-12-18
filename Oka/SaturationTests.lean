module

public import Oka.SaturationFibre

/-! Membership in finite and countably generated modules of cohomology classes, over the algebra of global functions on a Stein base. -/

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

variable (P : Classes u q M) (x : (under M).H q)
variable (hs : Coherent S (SheafOfModules.unit S))

include H hf hM hs

theorem finite_tests :
    (∀ Z : Set Y, Z.Finite → FibreApprox u q c a b P x Z) ↔
      edge u q M x ∈ saturate (onBase u q P) := by
  simp_rw [fibre_approx u q c a b P x _ hf hM]
  exact finite_iff D c _ _ b (grauert_on_support u a b hf hM q) H hs

theorem all_finite (h : let _ := over u q M; P.FG) :
    (∀ Z : Set Y, Z.Finite → FibreApprox u q c a b P x Z) ↔ x ∈ P := by
  let _ := over u q M
  have k : Saturated (onBase u q P) := fg D c _ b H
    (grauert_on_support u a b hf hM q) hs (h.map (edge u q M))
  rw [finite_tests u q c a b H hf hM P x hs,
      show saturate (onBase u q P) = _ from k,in_onBase u q a b H hf hM]

theorem all_discrete
    (h : let _ := over u q M; ∃ G : Set ((under M).H q), G.Countable ∧
      Submodule.span (Coeff S ⊤) G = P) :
    (∀ Z : Set Y, Remmert.Isolated Z → FibreApprox u q c a b P x Z) ↔ x ∈ P := by
  let _ := over u q M
  have k : CountablyGenerated (onBase u q P) := by
    obtain ⟨G,l,r⟩ := h
    refine ⟨edge u q M '' G,l.image _,?_⟩
    rw [← Submodule.map_span,r]
  simp_rw [fibre_approx u q c a b P x _ hf hM]
  exact (countable D c _ _ b (grauert_on_support u a b hf hM q) H hs k).trans
    (in_onBase u q a b H hf hM P x)
end Oka.Grauert.Saturation
