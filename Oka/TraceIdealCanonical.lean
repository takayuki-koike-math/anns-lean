module

public import Oka.TraceIdealProduct

/-! The reduction map for the inverse image of a quotient of arbitrary coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily CompactTrace TraceScalar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

abbrev cut (P : Ideals S) (M : SheafOfModules.{0} R) :=
  quotient d (IdealFamily.pulled u P) M

abbrev out (P : Ideals S) (M : SheafOfModules.{0} R) : M ⟶ cut u d P M :=
  proj d (IdealFamily.pulled u P) M

theorem kills (M : SheafOfModules.{0} R) (l : Local P) :
    KillsOver u p d P (out u d P M) :=
  of_kills u p d ((presents d M (l.pulled u)).kills d)

abbrev reduce (M : SheafOfModules.{0} R) (l : Local P) :=
  comparison u q p d (kills u p d M l)

theorem reduce_mk (l : Local P) (x : target f p M q) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p (cut u d P M) q
    reduce u q p d M l (Submodule.Quotient.mk x) = rightMap f p (out u d P M) q x :=
  apply_mk u q p d (kills u p d M l) x

theorem annihilated (M : SheafOfModules.{0} R) (l : Local P) :
    let _ := StalkRing.ring D p
    let _ := TraceGerm.moduleAt u.σ p (cut u d P M) q
    P p ≤ Module.annihilator (StalkRing.stalk S p) (target f p (cut u d P M) q) :=
  annihilator u q p d (kills u p d M l)
end Oka.Grauert.TraceIdeal
