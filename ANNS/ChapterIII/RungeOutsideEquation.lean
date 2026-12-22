module

public import ANNS.ChapterIII.RungeMeromorphicAlgebra
public import ANNS.ChapterIII.OhsawaDivisor
public import ANNS.ChapterIII.CartierUnderHom

/-! # ANNS III.2.179. The equation one on the complement of the pole divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

theorem off_iff (x : X) :
    ev _ x (sectionD P hP) ≠ 0 ↔ Cartier.value A.object x P = 1 := by
  obtain ⟨e,hx⟩ := at_point P x
  let y : e.domain := ⟨x,hx⟩
  have he : evalFrame _ ((bundle A P).data.localFrame e) x (sectionD P hP) =
      A.object.value y (coefficient hP e.defines) := frame_value P hP e y
  rw [Ne,← eval_zero_iff _ ((bundle A P).data.localFrame e) hx,he,
    A.object.value_eq_zero]
  change (¬ ¬ IsUnit (germAt A.object y.property (coefficient hP e.defines))) ↔
    Cartier.value A.object y.val P = 1
  rw [not_not,← coefficient_positive hP e.defines y,
    ← positive_one (LocalRing A.object y.val),same_positive,associated_one_iff_isUnit]

theorem defines_one (h : ∀ x ∈ U,Cartier.value A.object x P = 1) :
    Defines P (1 : (M A.object U)ˣ) := by
  apply defines_iff.mpr
  intro p
  rw [h p.val p.property]
  exact map_one _

theorem off_pow (h : ∀ x ∈ U,Cartier.value A.object x P = 1) (i : ℕ) :
    Defines (P^i) (1 : (M A.object U)ˣ) := by
  apply defines_one
  intro x hx
  rw [map_pow,h x hx,one_pow]

end ANNS.ChapterIII.CurveRunge
