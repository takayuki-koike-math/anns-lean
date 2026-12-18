module

public import Oka.IdealMapsSupport

/-! Functoriality in the coefficients and the ideal, and transition epimorphisms for nested ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

variable {L : SheafOfModules.{0} S} {Z : Ideals S}

theorem Kills.pre {t : N ⟶ L} (h : Kills c Q t) (v : M ⟶ N) (i : P ≤ Q) :
    Kills c P (v ≫ t) := by
  intro p x hx
  rw [ComplexStalk.comp]
  exact h _ _ (part_map c v (i p) x hx)

variable (v : M ⟶ N) (hN : N.IsFiniteType) (hQ : Local Q) (i : P ≤ Q)

def change : quotient c P M ⟶ quotient c Q N :=
  desc c (v ≫ proj c Q N) (((hQ.presents D c hN).kills c).pre c v i)

@[reassoc]
theorem change_comm : proj c P M ≫ change D c v hN hQ i = v ≫ proj c Q N :=
  commutes c _ _

theorem change_id (h : Local P) (hM : M.IsFiniteType) :
    change D c (𝟙 M) hM h (le_refl P) = 𝟙 _ := by
  rw [← cancel_epi (proj c P M),change_comm,Category.id_comp,Category.comp_id]

theorem change_comp (w : N ⟶ L) (hL : L.IsFiniteType) (hZ : Local Z) (j : Q ≤ Z) :
    change D c v hN hQ i ≫ change D c w hL hZ j =
      change D c (v ≫ w) hL hZ (i.trans j) := by
  rw [← cancel_epi (proj c P M),change_comm_assoc,change_comm,change_comm,Category.assoc]

theorem change_epi [Epi v] : Epi (change D c v hN hQ i) :=
  epi_of_epi_fac (change_comm D c v hN hQ i)
end Oka.Grauert.IdealFamily
