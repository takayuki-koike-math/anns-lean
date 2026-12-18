module

public import Oka.ClosedChangeSupport

/-! Base change for any finite global equations. Fibrewise flatness and surjectivity are needed only over their common zeros. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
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
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))

include a b hf hM hr

theorem compare_all (k : FlatAlong u M p d)
    (t : Function.Surjective (FlatFamily.beta u M c a b q p)) (l : List (Coeff S ⊤)) :
    Function.Bijective (Adic.compare u M q c p l) := by
  let _ := StalkRing.ring D p
  obtain ⟨C,hC⟩ := hf.cover a p
  have w : GoodCover R B f C.small C.s.toList := cover_leray C T g
  obtain ⟨V,i,hv,I,J,K,fI,fJ,fK,v,t',s⟩ :=
    (w.models u a b hf hM (cover_chart C hC)).matrices D c hr (bounded u) C.mem q
  have ht := flat_terms u c d b hf hM k C.smallStein C.s.toList
  have e := (fibre_lift u c a b hM ht C.smallStein (cover_chart C hC) C.mem q
    (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p) (s ⟨p,hv⟩)).mp t
  let _ := StalkRing.isLocal D b p
  rw [maximal_eq D b p] at e
  exact w.split_compare u p c b hM (cover_chart C hC) C.mem q l ht (s ⟨p,hv⟩)
    (split_iff_lift.mpr e)

theorem at_point (k : FlatAlong u M p d)
    (t : Function.Surjective (FlatFamily.beta u M c a b q p)) (l : List (Coeff S ⊤)) :
    Function.Bijective (morph c p (comparison u q M l)) :=
  (stalk_iff u q c p M l).mpr (compare_all u q c p d a b hf hM hr k t l)

theorem isIso (l : List (Coeff S ⊤)) (k : ∀ p, Vanishes D l p → FlatAlong u M p d)
    (t : ∀ p, Vanishes D l p → Function.Surjective (FlatFamily.beta u M c a b q p)) :
    IsIso (comparison u q M l) := by
  apply (iso_iff c _).mpr
  intro p
  by_cases h : Vanishes D l p
  · exact at_point u q c p d a b hf hM hr (k p h) (t p h) l
  · exact outside u q c p b h
end Oka.Grauert.ClosedChange
