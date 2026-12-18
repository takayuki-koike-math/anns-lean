module

public import Oka.DegreeMatrix

/-! Base change in one degree and the next alternating tail use the same matrix on an entire neighbourhood. -/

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
variable (P : LocalBase.Family D) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))

include a b hf hM flat

theorem bijective_iff (q : ℕ) (p : Y) :
    Function.Bijective (LocalBase.beta u M q c P a p) ↔
      Function.Surjective (LocalBase.beta u M q c P a p) :=
  LocalBase.flat_change u M q c p (P.equations p) a b hf hM d (P.only p) (P.regular p)
    (fun x _ => flat x) le_rfl

include hc hr

theorem degree_test (q : ℕ) (p : Y) :
    MatrixTest D (fun y => Function.Bijective (LocalBase.beta u M q c P a y))
      (alternating (dimensions u c M P) (q+1)) p := by
  obtain ⟨C,hC⟩ := hf.cover a p
  have r : GoodCover R B f C.small C.s.toList := cover_leray C T g
  have t := cover_chart C hC
  obtain ⟨U,V,i,J,F,H,hv,s,j⟩ := (r.models u a b hf hM t).pair hr (bounded u) C.mem (q+1)
  obtain ⟨fJ⟩ := j.finite
  obtain ⟨z,hz⟩ := (LocalTail.cons s j).sum
    (h := dimensions u c M P) (on_cover u c d a b hf hM hc P flat C hC)
  refine ⟨V,hv,H.I,F.I,H.finite,F.finite,H.m,z,fun y hy => ⟨?_,hz y hy⟩⟩
  let _ := StalkRing.ring D y
  have m : Presents (terms u c C.small C.s.toList y M) (q+1) ⊥
      (matrix D H.m hy) (matrix D F.m (i hy)) :=
    ⟨_,_,rfl,rfl,s.step D c hy,j.ready D c (i hy)⟩
  have e := fibre_test u c d a b hf hM (P.equations y) (P.only y) (P.regular y)
    (fun x _ => flat x) C.smallStein t (j.le (i hy)) q m
  exact e.trans ⟨fun l _ => l,fun l => l hy⟩
end Oka.Grauert.Perfect
