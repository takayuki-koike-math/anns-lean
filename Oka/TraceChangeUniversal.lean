module

public import Oka.TraceChangePoint

/-! A single surjectivity test on a fibre characterizes all locally finitely generated reductions at the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChange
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

include a b hf hM hr
variable (k : FlatAlong u M p d)
include k

include c in
theorem universal :
    Good u q p d M ↔ ∀ (P : Ideals S), Local P →
      Reduces u.σ p q (P p) (proj d (IdealFamily.pulled u P) M) := by
  constructor
  · intro t P l
    have e := l.pulled u
    exact reduces u q c p d a b hf hM hr (e.coherent T d hM) l
      (e.presents T d hM.1) (fun _ => k)
      (fun _ => (good_iff u q c p d a b hf hM hr k).mp t)
  intro h
  exact (h _ (IdealFamily.analytic D b (b.analytic_finite (Set.finite_singleton p)))).1

include c in
theorem arbitrary (t : Good u q p d M) (l : Local P) (h : Presents d (IdealFamily.pulled u P) v)
    (hN : Coherent R N) :
    Reduces u.σ p q (P p) v :=
  reduces u q c p d a b hf hM hr hN l h (fun _ => k)
    (fun _ => (good_iff u q c p d a b hf hM hr k).mp t)

include c in
theorem closed (t : Good u q p d M) (e : AnalyticSubset B E) :
    Reduces u.σ p q (Components.along D E p) (toClosed u d E M) :=
  (universal u q c p d a b hf hM hr k).mp t _ (IdealFamily.analytic D b e)
end Oka.Grauert.TraceChange
