module

public import Oka.DegreeGapZero

/-! Adjacent vanishing tests for universal base change and for local freeness of a single higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DegreeGap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S)) (hD : ∀ V, Function.Injective (D.map V))
variable (p : Y) (k : FlatAlong u M p d) (q : ℕ)

def Separated (M : SheafOfModules.{0} R) : Prop :=
  ∀ i, Vanishes u d p i M ∨ Vanishes u d p (i+1) M

include c a b hf hM hr k

theorem missing (t : Vanishes u d p q M ∨ Vanishes u d p (q+1) M) :
    ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q p d M l) :=
  (TraceIdeal.test u q c p d a b hf hM hr k).mp
    (t.elim (good u d p q) (previous u c d a b hf hM hr p k q))

theorem isolated (r : ∀ i, q = i+1 → Vanishes u d p i M)
    (s : Vanishes u d p (q+1) M) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M q) p n) ∧
      ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  have t := previous u c d a b hf hM hr p k q s
  exact ⟨(TraceChange.free_iff u q c p d a b hf hM hr k t).mpr
    (fun i e => good u d p i (r i e)),(TraceIdeal.test u q c p d a b hf hM hr k).mp t⟩

theorem simultaneous (w : Separated u d p M) : p ∉ ImageRank.singular u M :=
  (TraceChange.simultaneous u c p d a b hf hM hr k).mpr fun i =>
    (w i).elim (good u d p i) (previous u c d a b hf hM hr p k i)

theorem failure (t : ¬ TraceChange.Good u q p d M) :
    Nontrivial (target f p (closedCoefficients u d {p} M) q) ∧
      Nontrivial (target f p (closedCoefficients u d {p} M) (q+1)) :=
  ⟨not_subsingleton_iff_nontrivial.mp (mt (good u d p q) t),
    not_subsingleton_iff_nontrivial.mp (mt (previous u c d a b hf hM hr p k q) t)⟩
end Oka.Grauert.DegreeGap
