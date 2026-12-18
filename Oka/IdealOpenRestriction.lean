module

public import Oka.IdealOpenTransport

/-! The stalk identification intertwines module maps with their restrictions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {V W : Opens Y} (U : Opens Y) (z : U)
variable {I J : Type}
variable {P Q : Ideals S}

theorem open_comm (v : M ⟶ N) (x : G (subScalars U c) (Open.restrict U M) z) :
    StalkModule.fromOpen c N U z (morph (subScalars U c) z ((resF U S).map v) x) =
      morph c z.val v (StalkModule.fromOpen c M U z x) := by
  obtain ⟨V,_,hv,s,rfl⟩ := ComplexStalk.repr x (show z ∈ (⊤ : Opens U) from trivial)
  rw [morph_germ,StalkModule.fromOpen_germ,StalkModule.fromOpen_germ,morph_germ]
  rfl

include D in
theorem restrict_iff (v : M ⟶ N) :
    At (subScalars U c) (inside U P) ((resF U S).map v) z ↔ At c P v z.val :=
  at_open D c U z (StalkModule.fromOpen c M U z) (StalkModule.fromOpen_act c M U z)
    v _ (StalkModule.fromOpen c N U z) (open_comm c U z v) P

include D in
theorem Presents.restrict {v : M ⟶ N} (h : Presents c P v) :
    Presents (subScalars U c) (inside U P) ((resF U S).map v) :=
  (presents_iff _).mpr fun y => (restrict_iff D c U y v).mpr (h.at_stalk c y.val)

include D in
theorem Kills.restrict {v : M ⟶ N} (h : Kills c P v) :
    Kills (subScalars U c) (inside U P) ((resF U S).map v) := by
  intro y x hx
  apply (StalkModule.fromOpen c N U y).injective
  rw [open_comm,map_zero]
  exact h _ _ ((part_open D c U y (StalkModule.fromOpen c M U y)
    (StalkModule.fromOpen_act c M U y) P x).mp hx)
end Oka.Grauert.IdealFamily
