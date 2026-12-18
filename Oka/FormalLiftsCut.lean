module

public import Oka.FormalLiftsCongruence

/-! Recover an equation over an original base neighbourhood from one on an open restriction. A common family of arbitrary local ideals is allowed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable (V : Opens Y) (s : Sec N ⊤)

def piece (M : SheafOfModules.{0} R) (s : Sec M ⊤) :
    Sec (localSource (f := f) M V) ⊤ :=
  rst M (le_top (a := up (pre f V) ⊤)) s

theorem piece_map (t : Sec M ⊤) :
    action (cut (f := f) w V) ⊤ (piece (f := f) V M t) =
      piece (f := f) V N (action w ⊤ t) :=
  action_res w (le_top (a := up (pre f V) ⊤)) t

theorem around_global (e : ∃ t, action w ⊤ t = s) : Around (f := f) w p s := by
  obtain ⟨t,rfl⟩ := e
  exact ⟨⊤,trivial,rst M le_top t,action_res _ _ _⟩

theorem around_open (x : V) (e : Around (f := part f V) (cut (f := f) w V) x
    (piece (f := f) V N s)) :
    Around (f := f) w x.val s := by
  obtain ⟨W,hw,t,ht⟩ := e
  change action w (up (pre f V) (pre (part f V) W)) t =
    rst N (up_mono _ (le_top (a := pre (part f V) W))) (rst N le_top s) at ht
  refine ⟨up V W,(up_mem V x).mpr hw,rst M (eq_pre V f W).ge t,?_⟩
  rw [action_res,ht,rst_rst,rst_rst]

def LocalCongruence (s : Sec N ⊤) (n : ℕ) :=
  Congruence (openLift u P.U) (cut (f := f) w P.U) P.x P.list (piece (f := f) P.U N s) n

theorem reduce_section (t : Sec M ⊤) (n : ℕ) :
    LocalCongruence u w p P (action w ⊤ t) n := by
  apply around_global
  refine ⟨action (out (openLift u P.U) _ (mixed P.list n)) ⊤ (piece (f := f) P.U M t),?_⟩
  rw [action_comp,termMap,out_arrow,← action_comp,piece_map]
end Oka.Grauert.FormalLifts
