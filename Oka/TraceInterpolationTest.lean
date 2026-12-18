module

public import Oka.TraceInterpolationPrimary

/-! One higher order at each point tests simultaneous global realizability, uniformly for the cohomological degree and all assigned classes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceRestriction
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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)

include c a b hs hf hM r hA lA

theorem criterion (v : ∀ y : E, level u q y.val d (A' y) M (n y)) :
    (∃ x, ∀ y : E, jet u q y.val d (A' y) M (n y) x = v y) ↔
      ∀ y : E, ∃ w, send u q y.val d (A' y) M (n y) w = v y := by
  constructor
  · rintro ⟨x,hx⟩ y
    exact ⟨value f q y.val M x,hx y⟩
  intro h
  choose w hw using h
  obtain ⟨x,hx⟩ := simultaneous u q c d a b hs hf hM r A' hA lA n w
  exact ⟨x,fun y => (hx y _ le_rfl).trans (hw y)⟩

theorem all_orders (v : ∀ y : E, level u q y.val d (A' y) M (n y)) :
    (∃ x, ∀ y : E, jet u q y.val d (A' y) M (n y) x = v y) ↔
      ∀ y : E, ∀ m, ∀ h : n y ≤ m, ∃ w, down u q y.val d M (lA y) h w = v y := by
  rw [criterion u q c d a b hs hf hM r A' hA lA]
  exact forall_congr' fun y => (TraceStability.extendible u q c y.val d a b hf hM (lA y)
    (n y) (v y)).symm

theorem finite_test :
    ∃ j : E → ℕ, ∃ h : n ≤ j, ∀ m : E → ℕ, ∀ e : j ≤ m,
      ∀ (q : ℕ) (v : ∀ y : E, level u q y.val d (A' y) M (n y)),
      (∃ x, ∀ y : E, jet u q y.val d (A' y) M (n y) x = v y) ↔
        ∀ y : E, ∃ w, down u q y.val d M (lA y) ((h y).trans (e y)) w = v y := by
  choose j hj s using fun y : E => TraceStability.estimates u c y.val d a b hf hM (lA y) (n y)
  refine ⟨j,hj,fun m e q v => ?_⟩
  rw [criterion u q c d a b hs hf hM r A' hA lA]
  refine forall_congr' fun y => ?_
  exact Iff.of_eq (congrArg (fun V => v y ∈ V) (s y (m y) (e y) q).2.symm)
end Oka.Grauert.TraceInterpolation
