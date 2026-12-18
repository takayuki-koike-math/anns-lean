module

public import Oka.FormalComparisonDown
public import Oka.FormalComparisonQuotient

/-! The inverse system of cokernels of the actual finite-level coefficient maps, with no assumption on surjectivity of transitions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

abbrev defect (n : ℕ) :=
  ↥(cohomology u N q c p P n) ⧸ (level u w q c p P n).range

abbrev project (n : ℕ) : ↥(cohomology u N q c p P n) →ₗ[ℂ] defect u w q c p P n :=
  (level u w q c p P n).range.mkQ

def descend {i j : ℕ} (h : i ≤ j) :
    defect u w q c p P j →ₗ[ℂ] defect u w q c p P i := by
  apply Submodule.mapQ _ _ (lower u N q c p P h)
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(lower_natural u w q c p P h x).symm⟩

theorem descend_project {i j : ℕ} (h : i ≤ j) (x : cohomology u N q c p P j) :
    descend u w q c p P h (project u w q c p P j x) =
      project u w q c p P i (lower u N q c p P h x) := rfl

def defectArrows : Tower.Transitions (defect u w q c p P) :=
  fun k n => descend u w q c p P (Nat.le_add_left n k)

abbrev defects := ↥(Tower.limit (defectArrows u w q c p P))

def toDefects : compatible u N q c p P →ₗ[ℂ] defects u w q c p P :=
  Tower.map (project u w q c p P) (fun _ _ _ => rfl)

theorem descend_defect (z : defects u w q c p P) {i j : ℕ} (h : i ≤ j) :
    descend u w q c p P h (z.val j) = z.val i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact z.property k i

theorem project_iff (n : ℕ) (x : cohomology u N q c p P n) :
    project u w q c p P n x = 0 ↔ ∃ y, level u w q c p P n y = x :=
  Submodule.Quotient.mk_eq_zero _

variable [T2Space X] [T2Space Y] (a : Atlas A) (hp : P.closedAt D)

def classOf (n : ℕ) : E u q c p N →ₗ[ℂ] defect u w q c p P n :=
  (project u w q c p P n).comp (specialize u N q c p P a hp n)

theorem class_zero (n : ℕ) (v : E u q c p N) :
    classOf u w q c p P a hp n v = 0 ↔ Solves u w q c p P a hp v n :=
  project_iff u w q c p P n _

theorem descend_class {i j : ℕ} (h : i ≤ j) (x : E u q c p N) :
    descend u w q c p P h (classOf u w q c p P a hp j x) = classOf u w q c p P a hp i x := by
  rw [classOf,LinearMap.comp_apply,descend_project,lower_specialize]
  rfl
end Oka.Grauert.FormalComparison
