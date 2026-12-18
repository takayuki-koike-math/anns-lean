module

public import Oka.IsolatedLimit

/-! Dimension and exact base change tests for arbitrary isolated systems, independent of their neighbourhoods and generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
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
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

variable {J : Ideal (stalk S p)} (W V' Z : Equations S p J) (hw : W.closedAt D) (hv : V'.closedAt D) (hz : Z.closedAt D)

include d a b hf hw hv

theorem dimension (n : ℕ) :
    Module.finrank ℂ (cohomology u M q c p W n) =
      Module.finrank ℂ (cohomology u M q c p V' n) :=
  (rechart u q c p d a b hf W V' hw hv n).finrank_eq

theorem comparisons (n : ℕ) :
    let r := LocalAdic.change u M q c p W a hw n
    let s := LocalAdic.change u M q c p V' a hv n
    (Function.Injective r ↔ Function.Injective s) ∧
      (Function.Surjective r ↔ Function.Surjective s) := by
  intro r s
  exact TraceBase.compare_square (r := r) (s := s) (Function.bijective_id)
    (rechart u q c p d a b hf W V' hw hv n).bijective
    (change u q c p d a b hf W V' hw hv n)

theorem transitions (i n : ℕ) :
    let r := LocalAdic.transition u M q c p W i n
    let s := LocalAdic.transition u M q c p V' i n
    (Function.Injective r ↔ Function.Injective s) ∧
      (Function.Surjective r ↔ Function.Surjective s) := by
  intro r s
  exact TraceBase.compare_square (r := r) (s := s)
    (rechart u q c p d a b hf W V' hw hv (i+n)).bijective
    (rechart u q c p d a b hf W V' hw hv n).bijective
    (down u q c p d a b hf W V' hw hv i n)
end Oka.Grauert.Isolated
