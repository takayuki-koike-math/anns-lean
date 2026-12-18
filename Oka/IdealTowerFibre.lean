module

public import Oka.IdealTowerSubspace

/-! Surjectivity on any presentation of the fibre detects the intrinsic fibre condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

include a b hf hM hr

theorem global_maximal (k : FlatAlong u M p d) (hN : Coherent R N)
    (l : Global P) (h : Presents d (pulled u P) v) (j : P p = maximal D p)
    (t : Function.Surjective (pushMap u q c p v)) :
    Function.Surjective (FlatFamily.beta u M c a b q p) := by
  obtain ⟨L,w,e,hw,i⟩ := h.finite_model u c p d hf hM hN b l
  apply (beta_iff u q c p d a b hf hM hr k (e.trans j)).mpr
  apply (RegularSequence.onto_iff u M q c p L).mpr
  intro y
  obtain ⟨x,hx⟩ := t (pushMap u q c p w y)
  refine ⟨x,(i q).1 ?_⟩
  rw [← hx,← hw,Adic.push_comp]

omit a b hf hM hr [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem inside_maximal (U : Opens Y) (z : U) (j : P z.val = maximal D z.val) :
    inside U P z = maximal (openThick D U) z := by
  ext x
  unfold inside
  rw [j,Ideal.mem_comap]
  change StalkRing.eval D z.val (StalkRing.fromOpen S U z x) = 0 ↔
    StalkRing.eval (openThick D U) z x = 0
  rw [open_eval]
end Oka.Grauert.IdealFamily
