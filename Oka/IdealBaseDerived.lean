module

public import Oka.IdealBaseFibre

/-! A comparison on all higher direct images, without flatness, properness or finite generation of the global ideal. -/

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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}

abbrev higher (v : M ⟶ N) : Parameter.image u M q ⟶ Parameter.image u N q :=
  ((direct u.σ).rightDerived q).map v

theorem finite_square (l : List (Coeff S ⊤)) {w : Adic.Q u M l ⟶ N}
    (hw : out u M l ≫ w = v) :
    Adic.π D (Parameter.image u M q) l ≫
      ClosedChange.comparison u q M l ≫ higher u q w = higher u q v := by
  rw [← Category.assoc,ClosedChange.factor,higher,higher,ClosedChange.res,
    ← Functor.map_comp,hw]

theorem Kills.higher (b : Atlas B) (k : Global P) (h : Kills d (pulled u P) v) :
    Kills c P (higher u q v) := by
  intro y x hx
  obtain ⟨l,j,e⟩ := k.at_point D b y
  obtain ⟨w,hw⟩ := h.through u d j
  have ex : morph c y (Adic.π D (Parameter.image u M q) l) x = 0 :=
    ((finite_presentation c _ l D).2 y x).mpr (part_mono c _ y e.ge hx)
  rw [← finite_square u q l hw,ComplexStalk.comp,ex,map_zero]

def compare (b : Atlas B) (k : Global P) (h : Kills d (pulled u P) v) :
    quotient c P (Parameter.image u M q) ⟶ Parameter.image u N q :=
  desc c (higher u q v) (h.higher u q c d b k)

@[reassoc]
theorem compare_comm (b : Atlas B) (k : Global P) (h : Kills d (pulled u P) v) :
    proj c P (Parameter.image u M q) ≫ compare u q c d b k h = higher u q v :=
  commutes _ _ _
end Oka.Grauert.IdealFamily
