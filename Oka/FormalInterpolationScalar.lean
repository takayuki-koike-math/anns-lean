module

public import Oka.FormalFreeJoint

/-! Simultaneous approximation in the actual completed stalk module, prior to projection to the cohomology of a quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction LocalRank FormalFree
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
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)
variable {I : Type} [Fintype I]

omit [Fintype I] in
include c a b hs hf hM r hA in
theorem approximation (v : ∀ y : E, completion u q y.val M (A' y)) :
    ∃ x : (under M).H q, ∀ y : E, jet u q y.val M (A' y) (n y) (v y) =
      Submodule.Quotient.mk (show TraceTower.H u.σ y.val M q from
        TraceRestriction.restrict f y.val M q x) := by
  choose z hz using fun y : E =>
    Submodule.Quotient.mk_surjective _ (jet u q y.val M (A' y) (n y) (v y))
  obtain ⟨x,hx⟩ := TraceInterpolation.primary u q c a b hs hf hM r A' hA n z
  exact ⟨x,fun y => (hz y).symm.trans ((Submodule.Quotient.eq _).mpr (hx y)).symm⟩

omit [Fintype I] in
include c a b hs hf hM r hA in
theorem columns (v : ∀ y : E, I → completion u q y.val M (A' y)) :
    ∃ x : I → (under M).H q, ∀ y : E,
      let _ := StalkRing.ring D y.val
      Matches (A' y y.val) (v y) (TraceFrame.columns u q y.val x) (n y) := by
  choose x hx using fun i => approximation u q c a b hs hf hM r A' hA n (fun y => v y i)
  exact ⟨x,fun y i => hx i y⟩
end Oka.Grauert.FormalInterpolation
