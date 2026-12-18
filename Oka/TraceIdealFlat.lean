module

public import Oka.TraceIdealCanonical

/-! One maximal-ideal test controls the canonical comparison maps for all local ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase ProperBase IdealFamily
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
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

include a b c hf hM hr
variable (k : FlatAlong u M p d)
include k

theorem test :
    TraceChange.Good u q p d M ↔ ∀ (P : Ideals S) (l : Local P),
      Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  rw [TraceChange.universal u q c p d a b hf hM hr k]
  apply forall_congr'
  intro P
  apply forall_congr'
  intro l
  exact (bijective u q p d (kills u p d M l)).symm

theorem point (l : Local P) (j : P p = maximal D p) :
    Function.Bijective (TraceIdeal.reduce u q p d M l) ↔
      Function.Surjective (TraceIdeal.reduce u q p d M l) := by
  refine ⟨fun t => t.2,fun t => ?_⟩
  apply (test u q c p d a b hf hM hr k).mp _ P l
  apply (TraceChange.good_iff u q c p d a b hf hM hr k).mpr
  have h := l.pulled u
  exact (TraceChange.iff_maximal u q c p d a b hf hM hr k (h.coherent T d hM)
    l (presents d M h) j).mp ((onto u q p d (kills u p d M l)).mp t)
end Oka.Grauert.TraceIdeal
