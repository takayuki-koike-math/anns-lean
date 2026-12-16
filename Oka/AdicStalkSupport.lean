module

public import Oka.AdicNakayama

/-! A single pair of ideal powers detects the support of all higher direct images at any common zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))



theorem cut_detects (b : Atlas B) (hz : Vanishes D l p)
    (ht : Coherent S (Parameter.image u M q)) {j : ℕ}
    (e : Estimate u M c p (mixed l j) (mixed l 1)) :
    toCut u q c p M (mixed l j) = 0 ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  constructor
  · intro h
    apply (residue_detects D c p b ht (vanish_powers D p hz 0)).mp
    apply _root_.subsingleton_of_forall_eq 0
    intro x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (e.kernel q x (by rw [h]; rfl))
  · intro h
    refine LinearMap.ext fun x => ?_
    rw [germ_zero c h x,map_zero,LinearMap.zero_apply]

theorem step_zero_iff {i j : ℕ} (h : j ≤ i)
    (e : Estimate u M c p (mixed l i) (mixed l j)) :
    step u q c p M (mixed_le l h) = 0 ↔ toCut u q c p M (mixed l j) = 0 := by
  rw [← LinearMap.range_eq_bot,← LinearMap.range_eq_bot]
  exact iff_of_eq (congrArg (· = ⊥) ((step_range u M q c p e).trans
    (compare_range u M q c p _)))

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
include a b hf hM

theorem detect (hz : Vanishes D l p) :
    ∃ n ≥ 1, ∃ m ≥ n, ∀ j ≥ m, ∀ q : ℕ, ∀ h : n ≤ j,
      step u q c p M (mixed_le l h) = 0 ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  obtain ⟨n,hn,e⟩ := estimate u M c p a b hf hM l 1
  obtain ⟨m,hm,d⟩ := estimate u M c p a b hf hM l n
  refine ⟨n,hn,m,hm,fun j hj q h => ?_⟩
  exact (step_zero_iff u M q c p l h (d.deeper (mixed_le l hj))).trans
    (cut_detects u M q c p l b hz (grauert_on_support u a b hf hM q) e)

end Oka.Grauert.Adic
