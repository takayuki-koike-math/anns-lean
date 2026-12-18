module

public import Oka.CoverOpenFamily

/-! Independence of two local systems at a single flat fibre, including at points where base change fails. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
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

include a b hf hM hc

theorem dimension_independent (hr : Coherent S (SheafOfModules.unit S))
    (flat : FlatAlong u M p d) (P Q : Equations S p (maximal D p))
    (e : P.closedAt D) (e' : Q.closedAt D) (r : RegularSystem P) (r' : RegularSystem Q)
    (q : ℕ) :
    Module.finrank ℂ (cohomology u M q c p P 1) =
      Module.finrank ℂ (cohomology u M q c p Q 1) := by
  let _ := StalkRing.ring D p
  obtain ⟨C,hC⟩ := hf.cover a p
  have w : GoodCover R B f C.small C.s.toList := cover_leray C T g
  obtain ⟨V,i,hv,I,J,K,fI,fJ,fK,v,t,s⟩ :=
    (w.models u a b hf hM (cover_chart C hC)).matrices D c hr (bounded u) C.mem q
  have eq (L : Equations S p (maximal D p)) (only : L.closedAt D) (reg : RegularSystem L) :=
    fibre_rank u c d a b hf hM hc L only reg flat C.smallStein (cover_chart C hC) C.mem q
      (s ⟨p,hv⟩) (evaluation D v hv) (evaluation D t hv)
  exact Nat.add_right_cancel (Nat.add_right_cancel ((eq P e r).trans (eq Q e' r').symm))
end Oka.Grauert.Perfect
