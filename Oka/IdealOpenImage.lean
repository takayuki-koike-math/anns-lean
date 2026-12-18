module

public import Oka.IdealOpenRestriction

/-! The same compatibility for derived direct images, by naturality of open base change. -/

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
variable {P Q : Ideals S} {I : Type} (U : Opens Y) (z : U)
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}

abbrev restricted (v : M ⟶ N) : localSource (f := f) M U ⟶ localSource (f := f) N U :=
  (resF (Transfer.pre f U) R).map v

theorem Presents.on_source (h : Presents d (pulled u P) v) :
    Presents (subScalars (Transfer.pre f U) d) (pulled (openLift u U) (inside U P))
      (restricted (f := f) U v) := by
  rw [inside_pulled]
  exact h.restrict T d (Transfer.pre f U)

theorem Kills.on_source (h : Kills d (pulled u P) v) :
    Kills (subScalars (Transfer.pre f U) d) (pulled (openLift u U) (inside U P))
      (restricted (f := f) U v) := by
  rw [inside_pulled]
  exact h.restrict T d (Transfer.pre f U)

theorem image_comm (v : M ⟶ N) (x : localE u M q c U z) :
    imageOpen u N q c U z
      (morph (subScalars U c) z (higher (openLift u U) q (restricted (f := f) U v)) x) =
    morph c z.val (higher u q v) (imageOpen u M q c U z x) := by
  have e : higher (openLift u U) q (restricted (f := f) U v) ≫ (open_base_change u.σ U N q).inv =
      (open_base_change u.σ U M q).inv ≫ (resF U S).map (higher u q v) :=
    FormalLifts.open_inverse v q U u.σ
  change StalkModule.fromOpen c _ U z
    (morph (subScalars U c) z (open_base_change u.σ U N q).inv _) =
    morph c z.val (higher u q v) (StalkModule.fromOpen c _ U z
      (morph (subScalars U c) z (open_base_change u.σ U M q).inv x))
  erw [← ComplexStalk.comp (subScalars U c) (higher (openLift u U) q
    (restricted (f := f) U v)) (open_base_change u.σ U N q).inv x,e,ComplexStalk.comp]
  exact open_comm c U z (higher u q v) _

theorem higher_open :
    At (subScalars U c) (inside U P)
        (higher (openLift u U) q (restricted (f := f) U v)) z ↔
      At c P (higher u q v) z.val :=
  at_open D c U z (imageOpen u M q c U z) (imageOpen_act u M q c U z) _ _
    (imageOpen u N q c U z) (image_comm u q c U z v) P
end Oka.Grauert.IdealFamily
