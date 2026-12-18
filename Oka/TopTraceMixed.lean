module

public import Oka.TopTraceInterpolation

/-! For a general quotient, the top-degree bound and the flat base-change hypothesis can be used on different fibres of the zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality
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
variable {P Q : Ideals S} (l : Local P)
variable (ht : Adic.AtMost u q p (moduleSupport M))
variable {v : M ⟶ N} (h : Presents d (IdealFamily.pulled u P) v)

variable (hr : Coherent S (SheafOfModules.unit S))
variable (test : ∀ y ∈ zeros P, CohomologicalDimension.relative M y a hf ≤ q ∨
    (RegularSequence.FlatAlong u M y d ∧ TraceChange.Good u q y d M))

include a b hf hM l hr test

include h in
theorem mixed :
    Presents c P (higher u q v) := by
  have hN := coherent_via_iso (h.iso d T (l.pulled u) hM.1).symm ((l.pulled u).coherent T d hM)
  apply (IdealFamily.presents_iff c).mpr
  intro y
  by_cases e : y ∈ zeros P
  · rcases test y e with t|⟨k,s⟩
    · exact at_presentation u q c y d a b hf hM l
        ((CohomologicalDimension.relative_le u M q y a b hf).mp t) h
    exact local_at u q c y d a b hf hM hr hN l h (fun _ => k)
      (fun _ => (TraceBase.good u q c y d a b hf).mpr s)
  exact outside u q c y d a b hf h hN.1 e

theorem mixed_iso :
    IsIso (IdealFamily.comparison u q c d b l (h.kills d)) :=
  (l.presents_iff D c (grauert_on_support u a b hf hM q).1
    (comparison_comm u q c d b l (h.kills d))).mp (mixed u q c d a b hf hM l h hr test)
end Oka.Grauert.TopTrace
