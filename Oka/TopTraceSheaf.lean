module

public import Oka.TopTracePresentation

/-! Global quotient presentation and isomorphism of sheaves in top degree. The dimension bound is imposed only along the zero locus. -/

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
variable {v : M ⟶ N}

variable (bound : ∀ y ∈ zeros P, Adic.AtMost u q y (moduleSupport M))

include a b hf hM l bound

theorem presents (h : Presents d (IdealFamily.pulled u P) v) :
    Presents c P (higher u q v) := by
  apply (IdealFamily.presents_iff c).mpr
  intro y
  by_cases hy : y ∈ zeros P
  · exact at_presentation u q c y d a b hf hM l (bound y hy) h
  have hN := coherent_via_iso (h.iso d T (l.pulled u) hM.1).symm ((l.pulled u).coherent T d hM)
  exact outside u q c y d a b hf h hN.1 hy

theorem isIso (h : Presents d (IdealFamily.pulled u P) v) :
    IsIso (IdealFamily.comparison u q c d b l (h.kills d)) := by
  have t := grauert_on_support u a b hf hM q
  exact (l.presents_iff D c t.1 (comparison_comm u q c d b l (h.kills d))).mp
    (presents u q c d a b hf hM l bound h)

theorem canonical :
    Presents c P (higher u q (TraceIdeal.out u d P M)) :=
  presents u q c d a b hf hM l bound ((l.pulled u).presents T d hM.1)

theorem all_powers (n : ℕ) :
    Presents c (IdealFamily.power D P n) (higher u q (TraceTower.π u d P M n)) := by
  apply canonical u q c d a b hf hM (l.pow D n)
  intro y hy
  exact bound y (fun h => hy (by
    let _ := StalkRing.ring D y
    change P y ^ n = ⊤
    rw [h,← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]))
end Oka.Grauert.TopTrace
