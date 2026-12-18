module

public import Oka.ClosedChangeCompatibility

/-! Both sides of the sheaf comparison vanish away from the common zero locus. -/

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

theorem killed (M : SheafOfModules.{0} R) (z : Coeff S ⊤) (hz : z ∈ l) :
    times D (Parameter.image u (Q u M l) q) z = 0 := by
  have h : times T (Q u M l) (pull u.σ ⊤ z) = 0 :=
    cut_killed T M (List.mem_map_of_mem (f := pull u.σ ⊤) hz)
  rw [← derived_times,h,Horseshoe.derived_zero]

theorem cut_support (b : Atlas B) {p : Y} (h : p ∈ moduleSupport (Adic.cut D L l)) :
    Vanishes D l p :=
  fun _ hz => killed_off b (cut_killed D L hz) p h

theorem image_support (b : Atlas B) {p : Y}
    (h : p ∈ moduleSupport (Parameter.image u (Q u M l) q)) :
    Vanishes D l p :=
  fun z hz => killed_off b (killed u q M z hz) p h

theorem outside (b : Atlas B) (h : ¬ Vanishes D l p) :
    Function.Bijective (morph c p (comparison u q M l)) := by
  have s (x : G c (Adic.cut D (Parameter.image u M q) l) p) : x = 0 :=
    ComplexStalk.germ_zero c (fun t => h (cut_support b t)) x
  have t (x : G c (Parameter.image u (Q u M l) q) p) : x = 0 :=
    ComplexStalk.germ_zero c (fun r => h (image_support u q b r)) x
  exact ⟨fun x y _ => (s x).trans (s y).symm,fun y => ⟨0,(map_zero _).trans (t y).symm⟩⟩
end Oka.Grauert.ClosedChange
