module

public import Oka.IdealOpenImage

/-! Flat along the fibre, any global presentation of the maximal ideal detects surjectivity of the intrinsic comparison at that point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

include a b hf hM hr

theorem beta_iff (k : FlatAlong u M p d) (h : germIdeal p l = maximal D p) :
    Function.Surjective (FlatFamily.beta u M c a b q p) ↔
      Function.Surjective (Adic.compare u M q c p l) := by
  let _ := StalkRing.ring D p
  obtain ⟨C,hC⟩ := hf.cover a p
  have w : GoodCover R B f C.small C.s.toList := cover_leray C T g
  obtain ⟨V,i,hv,I,J,K,fI,fJ,fK,v,t',s⟩ :=
    (w.models u a b hf hM (cover_chart C hC)).matrices D c hr (bounded u) C.mem q
  have ht := flat_terms u c d b hf hM k C.smallStein C.s.toList
  have e := w.lift_compare u p c b hM (cover_chart C hC) C.mem q l ht (s ⟨p,hv⟩)
  rw [h] at e
  exact (fibre_lift u c a b hM ht C.smallStein (cover_chart C hC) C.mem q
    (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p)
    (s ⟨p,hv⟩)).trans e.symm
end Oka.Grauert.IdealFamily
