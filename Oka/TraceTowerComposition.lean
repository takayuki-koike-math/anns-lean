module

public import Oka.TraceTowerNatural

/-! Functoriality of simultaneous changes on the completed stalk modules. -/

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

theorem jet_ext {x y : completion u q p M P}
    (h : ∀ n, jet u q p M P n x = jet u q p M P n y) : x = y :=
  let _ := StalkRing.ring D p
  AdicCompletion.ext (I := P p) (M := H u.σ p M q) h

theorem completed_id (x : completion u q p M P) :
    completed u q p (𝟙 M) (le_refl P) x = x := by
  apply jet_ext u q p
  intro n
  rw [jet_completed]
  obtain ⟨z,r⟩ := Submodule.Quotient.mk_surjective _ (jet u q p M P n x)
  rw [← r,transport_mk,induced_id]

theorem completed_comp (v : M ⟶ N) (w : N ⟶ F) (e : P ≤ Q) (r : Q ≤ Z)
    (x : completion u q p M P) :
    completed u q p w r (completed u q p v e x) = completed u q p (v ≫ w) (e.trans r) x := by
  apply jet_ext u q p
  intro n
  rw [jet_completed,jet_completed,jet_completed]
  obtain ⟨z,h⟩ := Submodule.Quotient.mk_surjective _ (jet u q p M P n x)
  rw [← h,transport_mk,transport_mk,transport_mk,induced_comp]
end Oka.Grauert.TraceTower
