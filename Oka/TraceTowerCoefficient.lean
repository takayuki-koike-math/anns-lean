module

public import Oka.TraceIdealFlat

/-! Functorial quotient maps without finite type hypotheses, simultaneously in the module and in the ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceIdeal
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
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}

def change (v : M ⟶ N) (l : Local Q) (e : P ≤ Q) :
    TraceIdeal.cut u d P M ⟶ TraceIdeal.cut u d Q N :=
  desc d (v ≫ out u d Q N)
    (((TraceIdeal.presents d N (l.pulled u)).kills d).pre d v (pulled_mono u e))

@[reassoc]
theorem comm (v : M ⟶ N) (l : Local Q) (e : P ≤ Q) :
    out u d P M ≫ change u d v l e = v ≫ out u d Q N :=
  commutes _ _ _

theorem epi (v : M ⟶ N) [Epi v] (l : Local Q) (e : P ≤ Q) :
    Epi (change u d v l e) :=
  epi_of_epi_fac (comm u d v l e)

theorem identity (M : SheafOfModules.{0} R) (l : Local P) :
    change u d (𝟙 M) l (le_refl P) = 𝟙 _ := by
  rw [← cancel_epi (out u d P M),comm,Category.id_comp,Category.comp_id]

theorem comp (v : M ⟶ N) (w : N ⟶ F) (l : Local Q) (k : Local Z)
    (e : P ≤ Q) (t : Q ≤ Z) :
    change u d v l e ≫ change u d w k t = change u d (v ≫ w) k (e.trans t) := by
  rw [← cancel_epi (out u d P M),comm_assoc,comm,comm,Category.assoc]

theorem agrees (v : M ⟶ N) (l : Local Q) (e : P ≤ Q) (hN : N.IsFiniteType) :
    change u d v l e =
      IdealFamily.change T d v hN (l.pulled u) (pulled_mono u e) := rfl
end Oka.Grauert.TraceTower
