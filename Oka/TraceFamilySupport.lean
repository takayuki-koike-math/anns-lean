module

public import Oka.TraceGermComplex
public import Oka.ProperLinearBound

/-! Finiteness for the intrinsic action and the analytic nonvanishing locus under proper support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule Parameter Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

include a b hf hM

include c in
theorem finite :
    let _ := TraceGerm.moduleAt u.σ p M q
    Module.Finite (StalkRing.stalk S p) (target f p M q) :=
  TraceGerm.finite u.σ c p M hf q (grauert_on_support u a b hf hM q).1

include c in
theorem zero_iff :
    Subsingleton (target f p M q) ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  have e := SupportTrace.equiv u.σ c p M hf q
  exact (show Subsingleton (target f p M q) ↔ Subsingleton (source u.σ c p M q) from
    ⟨fun t => ⟨fun _ _ => e.injective (t.elim _ _)⟩,
      fun t => ⟨fun _ _ => e.symm.injective (t.elim _ _)⟩⟩).trans
      (Adic.stalk_zero_iff c p (grauert_on_support u a b hf hM q).1)

include c in
theorem locus_eq :
    locus f M q = moduleSupport (Parameter.image u M q) := by
  ext y
  change Nontrivial (target f y M q) ↔ _
  rw [← not_subsingleton_iff_nontrivial,zero_iff u q c y a b hf hM,not_not]

include u c in
theorem analytic :
    AnalyticSubset B (locus f M q) ∧ locus f M q ⊆ f '' moduleSupport M := by
  rw [locus_eq u q c a b hf hM]
  have e := higher_support u a b hf hM q
  exact ⟨e.1,e.2.1⟩
end Oka.Grauert.TraceFamily
