module

public import Oka.RingedDimensionJump

/-! Pointwise dimension bounds and support inclusions for the actual higher direct image on a general ringed complex space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {x : X} {y : Y} {E : Set X} {F : Set Y} {q n k : ℕ}

variable (h : ProperSupport f M) (s : SeparatedOnSupport f M) (t : Coherent R M)
include h s t

theorem support_jump (q : ℕ) :
    moduleSupport (((direct σ).rightDerived q).obj M) ⊆ a.jump b m M q := by
  rw [a.jump_eq b m t]
  exact LocalDimension.support_le (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas h t s q

theorem stalk_bound_at (hy : y ∈ moduleSupport (((direct σ).rightDerived q).obj M)) :
    ∃ x, f x = y ∧ q ≤ a.fibreModuleDim b m M x ∧
      b.moduleDim (((direct σ).rightDerived q).obj M) y + q ≤ a.moduleDim M x :=
  LocalDimension.higher_stalk (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas d c h s t hy

theorem stalk_sup (q : ℕ) (y : Y) :
    b.moduleDim (((direct σ).rightDerived q).obj M) y + q ≤
      ⨆ x : {z | f z = y ∧ q ≤ a.fibreModuleDim b m M z}, a.moduleDim M x.val :=
  LocalDimension.higher_sup (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas d c h s t q y

theorem stalk_bound (q : ℕ) (y : Y)
    (v : ∀ x, f x = y → q ≤ a.fibreModuleDim b m M x → a.moduleDim M x ≤ ((n+q : ℕ) : WithBot ℕ∞)) :
    b.moduleDim (((direct σ).rightDerived q).obj M) y ≤ n :=
  LocalDimension.higher_le (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas d c h s t q y v

include m in
theorem dimension_bound (q : ℕ) (v : ∀ x, a.moduleDim M x ≤ ((n+q : ℕ) : WithBot ℕ∞)) :
    ∀ y, b.moduleDim (((direct σ).rightDerived q).obj M) y ≤ n :=
  fun y => a.stalk_bound b m h s t q y (fun x _ _ => v x)

theorem uniform_vanishing (l : ∀ x, f x = y → a.fibreModuleDim b m M x ≤ n) :
    ∃ P : Opens Y, y ∈ P ∧ ∀ {L : SheafOfModules.{0} R}, moduleSupport L ⊆ moduleSupport M →
      Coherent R L → ∀ q > n, ZeroOn (((direct σ).rightDerived q).obj L) P :=
  LocalDimension.uniform_module (a.analytic.lift b.analytic m) a.analytic.atlas
    b.analytic.atlas d h s t l

theorem vanish (l : ∀ x, a.fibreModuleDim b m M x ≤ n) (k : n < q) :
    IsZero (((direct σ).rightDerived q).obj M) :=
  LocalDimension.vanishing (a.analytic.lift b.analytic m) a.analytic.atlas
    b.analytic.atlas h s t (fun y => (LocalDimension.fibre_bound_iff d
      (a.analytic.lift b.analytic m) a.analytic.atlas b.analytic.atlas t y n).mpr
        (fun x _ => l x)) k
end Oka.Grauert.Ringed.IsComplexSpace
