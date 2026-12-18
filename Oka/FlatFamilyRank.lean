module

public import Oka.FlatFamilyFree

/-! Rank and dimension of the analytic fibres under adjacent surjectivity. -/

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

theorem adjacent_iff (p : Y) (k : FlatAlong u M p d) (q : ℕ)
    (e : Function.Surjective (beta u M c a b (q+1) p)) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M (q+1)) p n) ↔
      Function.Surjective (beta u M c a b q p) := by
  rw [locally_free_iff u c d a b hf hM hr p k (q+1) e]
  simp

theorem size_eq (p : Y) (k : FlatAlong u M p d) (q : ℕ)
    (e : Function.Surjective (beta u M c a b q p)) :
    h u M c b q p = LocalRank.size D c (Parameter.image u M q) p :=
  (LinearEquiv.ofBijective _ ((bijective_iff u c d a b hf hM hr p k q).mpr e)).finrank_eq.symm

include hc in
theorem rank (p : Y) (k : FlatAlong u M p d) (q : ℕ)
    (e : Function.Surjective (beta u M c a b q p))
    (r : ∀ i, q = i+1 → Function.Surjective (beta u M c a b i p)) :
    LocalRank.FreeNear (Parameter.image u M q) p (h u M c b q p) := by
  rw [size_eq u c d a b hf hM hr p k q e]
  obtain ⟨n,hn⟩ := (locally_free_iff u c d a b hf hM hr p k q e).mpr r
  rwa [LocalRank.size_of_near D c _ p b hc hn]
end Oka.Grauert.FlatFamily
