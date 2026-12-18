module

public import Oka.FlatFamilyHigh

/-! Descent from the length bound and the intrinsic exceptional set, at any analytic base point. -/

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
variable {J K : Type}
include a b hf hM hr

theorem of_free (p : Y) (k : FlatAlong u M p d) (q : ℕ)
    (r : ∀ i, q < i → ∃ n, LocalRank.FreeNear (Parameter.image u M i) p n) :
    Function.Surjective (beta u M c a b q p) := by
  obtain ⟨m,t⟩ := high u c d a b hf hM p k
  have h : q ≤ q + m := Nat.le_add_right _ _
  generalize eq : q + m = n at h
  have hn := t n (by omega)
  clear eq
  induction h using Nat.decreasingInduction with
  | self => exact hn
  | of_succ i _ ih =>
    apply (adjacent_iff u c d a b hf hM hr p k i (ih fun j hj => r j (by omega))).mp
    exact r _ (by omega)

theorem tail_onto (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    p ∉ LocalBase.exceptional u M q ↔
      ∀ i ≥ q, Function.Surjective (beta u M c a b i p) := by
  rw [LocalBase.outside]
  constructor
  · intro t i hi
    exact of_free u c d a b hf hM hr p k i fun j hj => t j (hi.trans_lt hj)
  · intro t i hi
    exact (locally_free_iff u c d a b hf hM hr p k i (t i hi.le)).mpr
      fun j e => t j (by omega)

theorem tail (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    p ∉ LocalBase.exceptional u M q ↔
      ∀ i ≥ q, Function.Bijective (beta u M c a b i p) := by
  simp only [tail_onto u c d a b hf hM hr p k q,bijective_iff u c d a b hf hM hr p k]
end Oka.Grauert.FlatFamily
