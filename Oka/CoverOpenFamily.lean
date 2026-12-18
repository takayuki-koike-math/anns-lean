module

public import Oka.CoverOpenRank

/-! Upper semicontinuity and analytic jump loci in all degrees for flat families over regular local parameters. -/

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

def dimensions (M : SheafOfModules.{0} R) (P : LocalBase.Family D) (q : ℕ) (p : Y) :=
  LocalBase.number u M q c P p

include a b hf hM hc flat

omit [SecondCountableTopology Y] in
theorem on_cover {y : Y} (C : SteinPair A y) (hC : C.Covers f M) (q : ℕ) :
    Computes D c (complex u M C.small C.s.toList) C.base q (LocalBase.number u M q c P) := by
  intro p hp
  exact fibre_rank u c d a b hf hM hc (P.equations p) (P.only p) (P.regular p)
    (fun x _ => flat x) C.smallStein (cover_chart C hC) hp q

theorem calculate (p : Y) : Calculates D c (dimensions u c M P) p := by
  obtain ⟨C,hC⟩ := hf.cover a p
  have r : GoodCover R B f C.small C.s.toList := cover_leray C T g
  exact ⟨_,C.base,_,C.mem,r.models u a b hf hM (cover_chart C hC),bounded u,
    on_cover u c d a b hf hM hc P flat C hC⟩

include hr

theorem family_matrices (q : ℕ) (p : Y) :
    MatricesAt B (LocalBase.number u M q c P) p :=
  (calculate u c d a b hf hM hc P flat p).matrices hr q

theorem family_upper (q : ℕ) : UpperSemicontinuous (LocalBase.number u M q c P) :=
  upper (family_matrices u c d a b hf hM hc P flat hr q)

theorem family_jump (q k : ℕ) :
    AnalyticSubset B {p | k ≤ LocalBase.number u M q c P p} :=
  jump (family_matrices u c d a b hf hM hc P flat hr q) k

theorem family_independent (Q : LocalBase.Family D) (q : ℕ) (p : Y) :
    LocalBase.number u M q c P p = LocalBase.number u M q c Q p := by
  obtain ⟨C,hC⟩ := hf.cover a p
  have r : GoodCover R B f C.small C.s.toList := cover_leray C T g
  obtain ⟨V,i,hv,I,J,K,fI,fJ,fK,v,w,s⟩ :=
    (r.models u a b hf hM (cover_chart C hC)).matrices D c hr (bounded u) C.mem q
  have eq (L : LocalBase.Family D) := (on_cover u c d a b hf hM hc L flat C hC q).formula
    v w i ⟨p,hv⟩ (s ⟨p,hv⟩)
  exact Nat.add_right_cancel (Nat.add_right_cancel ((eq P).trans (eq Q).symm))
end Oka.Grauert.Perfect
