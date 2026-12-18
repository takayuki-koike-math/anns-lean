module

public import Oka.LocalTopChange
public import Oka.StalkNakayama
public import Oka.AdicNakayama

/-! A single positive level detects vanishing in top degree, via Nakayama over the analytic local ring. -/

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

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M)
variable (hp : P.closedAt D)
variable (hi : I ≤ maximal D p)
variable (ht : AtMost u q p (moduleSupport M)) (hM : Coherent R M)


include a b hf hi hM

theorem jet_detects (n : ℕ) :
    Subsingleton (jet u M q c p I (n+1)) ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  have e := (grauert_on_support u a b hf hM q).1
  rw [← stalk_zero_iff c p e]
  constructor
  · intro h
    let _ := StalkRing.ring D p
    let _ := structureAt c (Parameter.image u M q) p
    refine StalkModule.nakayama c (Parameter.image u M q) p D b e I hi n ?_
    intro x
    exact (Submodule.Quotient.mk_eq_zero (filtration u M q c p I (n+1))).mp
      (h.elim (Submodule.Quotient.mk x) 0)
  · intro h
    refine ⟨fun v w => ?_⟩
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact congrArg Submodule.Quotient.mk (h.elim v w)

include hp ht in
theorem top_detects (n : ℕ) :
    Subsingleton (cohomology u M q c p P (n+1)) ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  rw [← jet_detects u M q c p a b hf hi hM n]
  let e := topEquiv u M q c p P a b hf hp hi ht hM (n+1)
  exact ⟨fun h => ⟨fun _ _ => e.injective (h.elim _ _)⟩,
    fun h => ⟨fun _ _ => e.symm.injective (h.elim _ _)⟩⟩

end Oka.Grauert.LocalAdic
