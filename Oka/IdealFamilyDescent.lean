module

public import Oka.IdealFamilyFinite
public import Oka.ClosedChangeStalk

/-! Descent through the canonical quotient, tested on the actual stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

include c in
theorem zero (v : M ⟶ N) (h : ∀ p x, ComplexStalk.morph c p v x = 0) : v = 0 := by
  ext U x
  change action v U.unop x = 0
  apply FormalLifts.vanishes c
  intro y hy
  rw [← morph_germ,h]

def Kills (P : Ideals S) (v : M ⟶ N) : Prop :=
  ∀ p, ∀ x ∈ part c P M p, ComplexStalk.morph c p v x = 0

def Presents (P : Ideals S) (v : M ⟶ N) : Prop :=
  Epi v ∧ ∀ p x, ComplexStalk.morph c p v x = 0 ↔ x ∈ part c P M p

theorem Presents.kills {v : M ⟶ N} (h : Presents c P v) : Kills c P v :=
  fun p x hx => (h.2 p x).mpr hx

include D in
theorem Local.presents (h : Local P) (hM : M.IsFiniteType) :
    Presents c P (proj c P M) :=
  ⟨inferInstance,fun _ x => h.kernel D c hM x⟩

theorem Kills.condition {v : M ⟶ N} (h : Kills c P v) : incl c P M ≫ v = 0 := by
  apply zero c
  intro p x
  rw [ComplexStalk.comp]
  exact h p _ (into_condition c (part c P M) x)

def desc (v : M ⟶ N) (h : Kills c P v) : quotient c P M ⟶ N :=
  cokernel.desc (incl c P M) v (h.condition c)

@[reassoc]
theorem commutes (v : M ⟶ N) (h : Kills c P v) : proj c P M ≫ desc c v h = v :=
  cokernel.π_desc _ _ _

include D in
theorem Local.universal (h : Local P) (hM : M.IsFiniteType) (v : M ⟶ N) :
    Kills c P v ↔ ∃! w : quotient c P M ⟶ N, proj c P M ≫ w = v := by
  constructor
  · exact fun k => ⟨desc c v k,commutes c v k,fun t et =>
      (cancel_epi (proj c P M)).mp (et.trans (commutes c v k).symm)⟩
  rintro ⟨w,rfl,_⟩ p x hx
  rw [ComplexStalk.comp,(h.kernel D c hM x).mpr hx,map_zero]
end Oka.Grauert.IdealFamily
