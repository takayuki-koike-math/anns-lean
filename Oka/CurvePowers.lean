module

public import Oka.CurveIndex
public import Oka.LinearPower
public import Oka.StalkPowerBound

/-! Powers of the parameter on a coherent stalk. Reduction dimension equals n times rank plus the dimension killed by that power. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound Presentation
variable [Fintype I] [Fintype J]
open LinearReduction


theorem mult_pow (M : SheafOfModules.{0} B.R) (p : Y) (n : ℕ) :
    scale (unthick B) c.atlas.scalars M p (c.parameter p ^ n) = mult c M p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,scale,Parameter.times_one]
    ext x
    exact ComplexStalk.id _ x
  | succ n ih =>
    rw [pow_succ,pow_succ']
    ext x
    rw [scale_mul,ih]
    rfl

theorem power_injective (h : Function.Injective (mult c N p)) (n : ℕ) :
    Function.Injective ⇑(mult c N p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Function.injective_id
  | succ n ih => rw [pow_succ']; exact h.comp ih

theorem power_matrix {s : I → Sec N U} (hp : p ∈ U) (n : ℕ) (x : Rows c I p) :
    matrix c s hp ((mult c (tuples B.R I) p ^ n) x) =
      (mult c N p ^ n) (matrix c s hp x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (matrix_mult c s hp _).trans (congrArg (mult c N p) ih)

abbrev powerSize (N : SheafOfModules.{0} B.R) (p : Y) (n : ℕ) :=
  Module.finrank ℂ (Red (mult c N p ^ n))

abbrev powerDefect (N : SheafOfModules.{0} B.R) (p : Y) (n : ℕ) :=
  Module.finrank ℂ ↥(mult c N p ^ n).ker

theorem tuple_growth (p : Y) (n : ℕ) :
    FiniteDimensional ℂ (Red (mult c (tuples B.R I) p ^ n)) ∧
      powerSize c (tuples B.R I) p n = n * Fintype.card I := by
  have := finite c (tuples_finite (I := I) c).1 p
  rw [← tuples_rank c p]
  exact power_dimension _ (tuples_injective c p) n

theorem power_index {s : I → Sec N U} {t : J → Sec (tuples B.R I) V}
    (hu : p ∈ U) (hv : p ∈ V) (he : ShortLinear (matrix c t hv) (matrix c s hu)) (n : ℕ) :
    FiniteDimensional ℂ ↥(mult c N p ^ n).ker ∧
    FiniteDimensional ℂ (Red (mult c N p ^ n)) ∧
      n * Fintype.card I + powerDefect c N p n = n * Fintype.card J + powerSize c N p n := by
  obtain ⟨fi,hi⟩ := tuple_growth (I := I) c p n
  obtain ⟨fj,hj⟩ := tuple_growth (I := J) c p n
  rw [← hi,← hj]
  have h := LinearReduction.index he (power_matrix c hv n) (power_matrix c hu n)
    (power_injective c (tuples_injective c p) n)
  exact ⟨h.1,Module.Finite.of_surjective _ (onto_mod he (power_matrix c hu n)),h.2⟩

end Oka.Grauert.Curve
