module

public import Oka.OpenLift
public import Oka.StalkModuleStructure

/-! The stalk over a smaller open set, via common representatives of module germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open Stein.Open Locality
variable (c) (M) (U : Opens Y) (x : U)


theorem open_iff {L K : Opens U} {h : x ∈ L} {k : x ∈ K}
    {s : Sec M (up U L)} {t : Sec M (up U K)} :
    ComplexStalk.germ (subScalars U c) (Open.restrict U M) h s =
        ComplexStalk.germ (subScalars U c) (Open.restrict U M) k t ↔
      ComplexStalk.germ c M ((up_mem U x).mpr h) s =
        ComplexStalk.germ c M ((up_mem U x).mpr k) t := by
  constructor
  · intro e
    obtain ⟨P,hp,i,j,eq⟩ := ComplexStalk.common e
    have hh : rst M (up_mono U i) s = rst M (up_mono U j) t := eq
    rw [← at_res c (up_mono U i) ((up_mem U x).mpr hp) s,
      ← at_res c (up_mono U j) ((up_mem U x).mpr hp) t,hh]
  · intro e
    obtain ⟨P,hp,i,j,eq⟩ := ComplexStalk.common e
    have hh := congrArg (rst M (Open.cut U P)) eq
    rw [rst_rst,rst_rst] at hh
    have hj : rst (Open.restrict U M) (Open.lift U i) s =
        rst (Open.restrict U M) (Open.lift U j) t := hh
    rw [← at_res (subScalars U c) (M := Open.restrict U M) (Open.lift U i) (show x ∈ down U P from hp) s,
      ← at_res (subScalars U c) (M := Open.restrict U M) (Open.lift U j) (show x ∈ down U P from hp) t,hj]

theorem open_exists (y : G (subScalars U c) (Open.restrict U M) x) :
    ∃ v : G c M x.val, ∀ (L : Opens U) (h : x ∈ L) (s : Sec M (up U L)),
      ComplexStalk.germ (subScalars U c) (Open.restrict U M) h s = y →
        v = ComplexStalk.germ c M ((up_mem U x).mpr h) s := by
  obtain ⟨P,_,hp,t,rfl⟩ := ComplexStalk.repr y (show x ∈ (⊤ : Opens U) from trivial)
  exact ⟨ComplexStalk.germ c M ((up_mem U x).mpr hp) t,fun _ _ _ e =>
    (open_iff c M U x).mp e.symm⟩

def openFun (y : G (subScalars U c) (Open.restrict U M) x) : G c M x.val :=
  (open_exists c M U x y).choose

theorem openFun_germ {L : Opens U} (h : x ∈ L) (s : Sec M (up U L)) :
    openFun c M U x (ComplexStalk.germ (subScalars U c) (Open.restrict U M) h s) =
      ComplexStalk.germ c M ((up_mem U x).mpr h) s :=
  (open_exists c M U x _).choose_spec L h s rfl

theorem openFun_act (z : stalk (Open.ring U S) x)
    (y : G (subScalars U c) (Open.restrict U M) x) :
    openFun c M U x (act z y) = act (StalkRing.fromOpen S U x z) (openFun c M U x y) := by
  obtain ⟨L,h,a,s,rfl,rfl⟩ := representatives z y
  rw [act_germ,openFun_germ,StalkRing.fromOpen_germ,openFun_germ,act_germ]

end Oka.Grauert.StalkModule
