module

public import Oka.IdealBaseStalk

/-! Cohomology and base change for arbitrary global ideals at a point, with hypotheses required only on the vanishing set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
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

variable (hN : Coherent R N) (k : Global P) (h : Presents d (pulled u P) v)
include a b hf hM hr hN k h

theorem at_point (flat : p ∈ zeros P → FlatAlong u M p d)
    (surj : p ∈ zeros P → Function.Surjective (FlatFamily.beta u M c a b q p)) :
    At c P (higher u q v) p := by
  obtain ⟨l,w,e,hw,i⟩ := h.finite_model u c p d hf hM hN b k
  have r : Function.Bijective (morph c p (ClosedChange.comparison u q M l)) := by
    by_cases hp : p ∈ zeros P
    · exact ClosedChange.at_point u q c p d a b hf hM hr (flat hp) (surj hp) l
    apply ClosedChange.outside u q c p b
    intro hv
    exact hp ((zeros_iff D b _ p).mpr (e ▸ (germIdeal_maximal p D l).mpr hv))
  have j : Function.Bijective (morph c p (ClosedChange.comparison u q M l ≫ higher u q w)) := by
    have eq : ⇑(morph c p (ClosedChange.comparison u q M l ≫ higher u q w)) =
        morph c p (higher u q w) ∘ morph c p (ClosedChange.comparison u q M l) :=
      funext (ComplexStalk.comp c _ _)
    rw [eq]
    exact (i q).comp r
  have z : At c P (Adic.π D (Parameter.image u M q) l) p :=
    ((finite_presentation c _ l D).at_stalk c p).congr c e
  exact z.comp c (finite_square u q l hw) j

theorem higher_presents (flat : ∀ y ∈ zeros P, FlatAlong u M y d)
    (surj : ∀ y ∈ zeros P, Function.Surjective (FlatFamily.beta u M c a b q y)) :
    Presents c P (higher u q v) :=
  (presents_iff c).mpr fun y =>
    at_point u q c y d a b hf hM hr hN k h (flat y) (surj y)
end Oka.Grauert.IdealFamily
