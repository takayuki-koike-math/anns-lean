module

public import ANNS.ChapterIII.FiberMinimalErrors

/-! # ANNS III.2.207–208. Constant unitary cochains attaining the distance and their scaled coboundaries -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

theorem error_nonneg (a : Edges U Torus) (m : ℕ) : 0 ≤ error a m :=
  distance_nonneg (unitary (twist a m))

def unit (a : Edges U Torus) (m : ℕ) : I → ℂ :=
  (minimum (unitary (twist a m))).2.choose

theorem norm_unit (a : Edges U Torus) (m : ℕ) (i : I) : ‖unit a m i‖ = 1 :=
  (minimum (unitary (twist a m))).2.choose_spec.1 i

theorem unit_bound (a : Edges U Torus) (m : ℕ) :
    Residual U (transition (twist a m)) (fun i _ => unit a m i) (error a m) :=
  (minimum (unitary (twist a m))).2.choose_spec.2

def primitive (a : Edges U Torus) (m : ℕ) (v : ℝ) (i : I) (_ : X) :=
  (v:ℂ) * unit a m i / (error a m : ℂ)

def difference (a : Edges U Torus) (m : ℕ) (v : ℝ) (i j : I) (x : X) :=
  transition (twist a m) i j x * primitive a m v j x - primitive a m v i x

theorem primitive_hol (B : Atlas X) (a : Edges U Torus) (m : ℕ) (v : ℝ) :
    Hol B U (primitive a m v) := fun _ _ _ => analyticAt_const

theorem primitive_norm (a : Edges U Torus) (m : ℕ) (v : ℝ) (i : I) (x : X) :
    ‖primitive a m v i x‖ = |v| / error a m := by
  rw [primitive,norm_div,norm_mul,norm_unit,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)]

theorem difference_formula (a : Edges U Torus) (m : ℕ) (v : ℝ) (i j : I) (x : X) :
    difference a m v i j x = (v:ℂ) *
      (transition (twist a m) i j x * unit a m j - unit a m i) / (error a m : ℂ) := by
  unfold difference primitive
  ring

theorem difference_bound (a : Edges U Torus) (m : ℕ) (v : ℝ)
    (hi : x ∈ U i) (hj : x ∈ U j) : ‖difference a m v i j x‖ ≤ |v| := by
  rw [difference_formula,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)]
  rcases (error_nonneg a m).eq_or_lt with e|h
  · rw [← e,div_zero]
    exact abs_nonneg _
  exact (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left (unit_bound a m i j x hi hj) (abs_nonneg v))

theorem equation (a : Edges U Torus) (m : ℕ) (v : ℝ) :
    Overlap.equationAt a m (difference a m v) (primitive a m v) := by
  intro i j x _ _
  rw [difference,twist,transition_power]

theorem difference_hol (B : Atlas X) (a : Edges U Torus) (m : ℕ) (v : ℝ)
    (hi : x ∈ U i) (hj : x ∈ U j) : B.Good (difference a m v i j) x := by
  have e : B.Good (fun _ => difference a m v i j x) x := analyticAt_const
  apply e.congr
  filter_upwards [Overlap.eventual_transition (twist a m) hi hj] with y k
  unfold difference
  rw [k]
  rfl

end ANNS.ChapterIII.FiberExpansion.Sharp
