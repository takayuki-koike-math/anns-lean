module

public import Oka.AnalyticChartPresentation
public import Oka.ClosedQuotientInclusion

/-! Local analytic presentations descend to every locally finitely defined closed subspace, with no radical condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize RegularSequence AnalyticGerm AnalyticEvaluation
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {D : Functions Z}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {x : X} {y : Y} {z : Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {T : Thickening R A} {E : Thickening S B}
variable {P : Opens X} {U : Opens Y}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {b : Atlas B} {i : X → Y} {μ : ∀ x : X, baseStalk B (i x) →+* stalk R x}

variable {G : Thickening L D} {e : ℂ →+* Coeff L ⊤}

theorem Presentation.pull {u : Layers.Lift T E g} {j : Y → Z} {a : Atlas D}
    {ν : ∀ y : Y, baseStalk D (j y) →+* stalk S y}
    (h : Presentation E c a j ν (f x))
    (p : Preserves u d c) (q : Function.Surjective (pullAt u x)) :
    Presentation T d a (j ∘ f) (fun y => (pullAt u y).comp (ν (f y))) x where
  cont := h.cont.comp f.hom.continuous.continuousAt
  onto := q.comp h.onto
  residue := (f.hom.continuous.continuousAt.eventually h.residue).mono fun t ht r =>
    (eval_pullAt u t _).trans (ht r)
  constants := (f.hom.continuous.continuousAt.eventually h.constants).mono fun t ht w =>
    (congrArg (pullAt u t) (ht w)).trans (p t w)
  sections w hw := SectionAt.pull u (h.sections w hw)

theorem PresentedAt.pull {u : Layers.Lift T E g} (h : PresentedAt E c (f x))
    (p : Preserves u d c) (q : Function.Surjective (pullAt u x)) :
    PresentedAt T d x := by
  obtain ⟨Z,_,D,a,j,ν,k⟩ := h
  exact ⟨Z,_,D,a,_,_,k.pull p q⟩

theorem Presented.pull {u : Layers.Lift T E g} (h : Presented E c)
    (p : Preserves u d c) (q : ∀ x, Function.Surjective (pullAt u x)) :
    Presented T d := fun x => (h (f x)).pull p (q x)

variable (E) (F : IdealFamily.Ideals S) (b : Atlas B) (h : IdealFamily.Local F)

theorem inclusion (c : ℂ →+* Coeff S ⊤) :
    Preserves (ClosedQuotient.inclusionLift E F b h)
      (ClosedQuotient.constants E F c (IdealFamily.zeros F)) c :=
  (preserves_iff _).mpr fun _ => rfl

theorem quotient (hc : Presented E c) :
    Presented (ClosedQuotient.thick E F b h)
      (ClosedQuotient.constants E F c (IdealFamily.zeros F)) :=
  hc.pull (inclusion E F b h c) (ClosedQuotient.pull_surjective E F b h)
end Oka.Grauert.AnalyticChart
