module

public import Oka.FlatFamilyNear

/-! Vanishing on a fibre, the support of the higher direct image and the highest surviving degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
include a b hf hM hc flat hr

omit flat in
theorem vanish (q : ℕ) (p : Y) (k : FlatAlong u M p d) (t : h u M c b q p = 0) :
    p ∉ moduleSupport (Parameter.image u M q) ∧ Function.Bijective (beta u M c a b q p) := by
  have := finite u M c a b hf hM hc q p
  have ht : Subsingleton (H u M c b q p) := Module.finrank_zero_iff.mp t
  have e : Function.Surjective (beta u M c a b q p) := fun y => ⟨0,ht.elim _ _⟩
  have r := size_eq u c d a b hf hM hr p k q e
  exact ⟨(LocalRank.size_zero D c _ p b hc (grauert_on_support u a b hf hM q).1).mp
    (r.symm.trans t),(bijective_iff u c d a b hf hM hr p k q).mpr e⟩

omit flat in
theorem zero_iff (q : ℕ) (p : Y) (k : FlatAlong u M p d) :
    h u M c b q p = 0 ↔
      p ∉ moduleSupport (Parameter.image u M q) ∧ Function.Surjective (beta u M c a b q p) := by
  constructor
  · intro e
    have t := vanish u c d a b hf hM hc hr q p k e
    exact ⟨t.1,t.2.2⟩
  · rintro ⟨t,e⟩
    exact (size_eq u c d a b hf hM hr p k q e).trans
      ((LocalRank.size_zero D c _ p b hc (grauert_on_support u a b hf hM q).1).mpr t)

omit flat in
theorem zero_above (q : ℕ) (p : Y) (k : FlatAlong u M p d)
    (e : ∀ i, q < i → h u M c b i p = 0) :
    p ∉ LocalBase.exceptional u M q :=
  (LocalBase.outside u M q p).mpr fun i hi =>
    ⟨0,LocalRank.free_zero _ _ (vanish u c d a b hf hM hc hr i p k (e i hi)).1⟩
end Oka.Grauert.FlatFamily

