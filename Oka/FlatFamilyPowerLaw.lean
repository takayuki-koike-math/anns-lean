module

public import Oka.FlatChangeAdjacent
public import Oka.FlatFamilyCohomology

/-! A single outgoing matrix tests all point-supported base changes, assuming flatness only along the fibre. -/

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

theorem power_law (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    let _ := StalkRing.ring D p
    ∃ (J K : Type), ∃ (_ : Fintype J) (_ : Fintype K),
      ∃ G : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p),
      ∀ (H : Ideal (stalk S p)) (P : Equations S p H) (only : P.closedAt D) (n : ℕ),
        (Function.Surjective (LocalAdic.change u M q c p P a only n) ↔
          KernelLift (H ^ n) G) ∧
        (KernelLift (maximal D p) G →
          Function.Bijective (LocalAdic.change u M q c p P a only n)) := by
  let _ := StalkRing.ring D p
  obtain ⟨C,hC⟩ := hf.cover a p
  have w : GoodCover R B f C.small C.s.toList := cover_leray C T g
  obtain ⟨V,i,hv,I,J,K,fI,fJ,fK,v,t,s⟩ :=
    (w.models u a b hf hM (cover_chart C hC)).matrices D c hr (bounded u) C.mem q
  have ht := flat_terms u c d b hf hM k C.smallStein C.s.toList
  refine ⟨J,K,fJ,fK,matrix D t hv,fun H P only n => ?_⟩
  exact ⟨lift_powers u c a b hM ht C.smallStein (cover_chart C hC) C.mem q P only n (s ⟨p,hv⟩),
    change_powers u c a b hM ht C.smallStein (cover_chart C hC) C.mem q P only n (s ⟨p,hv⟩)⟩
end Oka.Grauert.FlatFamily

