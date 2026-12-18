module

public import Oka.FlatFamilyTail

/-! All higher direct images, the singular locus and simultaneous comparison for point-supported ideals. -/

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

theorem tail_powers (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    p ∉ LocalBase.exceptional u M q ↔
      ∀ i ≥ q, ∀ (H : Ideal (stalk S p)) (P : Equations S p H) (only : P.closedAt D)
        (n : ℕ), Function.Bijective (LocalAdic.change u M i c p P a only n) := by
  rw [tail_onto u c d a b hf hM hr p k]
  exact ⟨fun e i hi _ => change_powers u c d a b hf hM hr p k i (e i hi),
    fun h i hi => (h i hi _ (LocalAdic.coordinates D b p)
      (LocalAdic.coordinates_closed D b p) 1).2⟩

theorem all_degrees (p : Y) (k : FlatAlong u M p d) :
    (∀ i, ∃ n, LocalRank.FreeNear (Parameter.image u M i) p n) ↔
      ∀ i, Function.Surjective (beta u M c a b i p) :=
  ⟨fun t i => of_free u c d a b hf hM hr p k i (fun j _ => t j),
   fun t i => (locally_free_iff u c d a b hf hM hr p k i (t i)).mpr (fun j _ => t j)⟩

theorem simultaneous (p : Y) (k : FlatAlong u M p d) :
    p ∉ ImageRank.singular u M ↔ ∀ i, Function.Bijective (beta u M c a b i p) := by
  simp only [ImageRank.outside,all_degrees u c d a b hf hM hr p k,
    bijective_iff u c d a b hf hM hr p k]

include c in
theorem zeroth_locus (p : Y) (k : FlatAlong u M p d) :
    p ∈ LocalBase.exceptional u M 0 ↔ p ∈ ImageRank.singular u M := by
  apply not_iff_not.mp
  rw [tail u c d a b hf hM hr p k,simultaneous u c d a b hf hM hr p k]
  exact ⟨fun t i => t i (Nat.zero_le i),fun t i _ => t i⟩
end Oka.Grauert.FlatFamily
