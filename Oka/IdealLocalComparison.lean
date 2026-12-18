module

public import Oka.IdealLocalPoint

/-! The canonical comparison is defined for every locally generated ideal and any map annihilating its pullback. -/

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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}

variable [T2Space Y]

theorem Kills.local_higher (b : Atlas B) (l : Local P) (h : Kills d (pulled u P) v) :
    Kills c P (IdealFamily.higher u q v) := by
  intro y x hx
  obtain ⟨U,hy,t⟩ := l.near y
  let z : U := ⟨y,hy⟩
  obtain ⟨r,rfl⟩ := (imageOpen u M q c U z).surjective x
  have m := (part_open D c U z (imageOpen u M q c U z)
    (imageOpen_act u M q c U z) P r).mpr hx
  have e := (h.on_source u U d).higher (openLift u U) q (subScalars U c)
    (subScalars (Transfer.pre f U) d) (sub_atlas b U) (t U le_rfl) z r m
  exact (image_comm u q c U z v r).symm.trans
    ((congrArg (imageOpen u N q c U z) e).trans (map_zero _))

def comparison (b : Atlas B) (l : Local P) (h : Kills d (pulled u P) v) :
    quotient c P (Parameter.image u M q) ⟶ Parameter.image u N q :=
  desc c (higher u q v) (h.local_higher u q c d b l)

@[reassoc]
theorem comparison_comm (b : Atlas B) (l : Local P) (h : Kills d (pulled u P) v) :
    proj c P (Parameter.image u M q) ≫ comparison u q c d b l h = higher u q v :=
  commutes _ _ _
end Oka.Grauert.IdealFamily


