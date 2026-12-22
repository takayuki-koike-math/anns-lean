module

public import ANNS.ChapterIII.OhsawaCriticalTrace
public import ANNS.ChapterIII.LeviScalar

/-! # ANNS III.2.193(i). Chain rule for the Levi trace and the nonnegative gradient correction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}

theorem trace_add (G M N : OneOne.Mat n) :
    traceForm G (M+N) = traceForm G M + traceForm G N := by
  rw [traceForm,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  rfl

theorem trace_smul (G M : OneOne.Mat n) (a : ℝ) :
    traceForm G (a • M) = a * traceForm G M := by
  rw [traceForm,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re]
  rfl

theorem trace_continuous (d : A.RealCOn ∞ ψ univ) :
    Continuous (traceLevi g ψ) := by
  exact (continuous_gammaSum g (weightedMetric b d) (le_refl n)).congr
    (weighted_trace d g)

theorem row_ne {f : H n → ℝ} {z : H n} (hf : DifferentiableAt ℝ f z)
    (w : fderiv ℝ f z ≠ 0) : row f z ≠ 0 := by
  intro a
  apply partial_ne_zero hf w
  apply LinearMap.ext
  intro v
  conv_lhs => rw [← NormalCoordinates.coordinates_sum v]
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul,show del f z (OneOne.e i) = 0 from congrFun a i,smul_zero]

def firstTrace (x : X) (f : X → ℝ) :=
  traceForm (g.val x) (rankOne (f ∘ (b.coord x).symm) (b.coord x x))

theorem firstTrace_nonneg (x : X) (f : X → ℝ) : 0 ≤ firstTrace g x f := by
  rw [firstTrace,traceForm,rankOne,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  exact (Complex.nonneg_iff.mp ((g.property.1 x).inv.posSemidef.dotProduct_mulVec_nonneg _)).1

theorem firstTrace_pos (d : A.RealCOn ∞ ψ univ)
    (w : fderiv ℝ (ψ ∘ (b.coord x).symm) (b.coord x x) ≠ 0) : 0 < firstTrace g x ψ := by
  rw [firstTrace,traceForm,rankOne,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  have a : ContDiffAt ℝ ∞ (ψ ∘ (b.coord x).symm) (b.coord x x) :=
    (Atlas.realC_iff (b.admitted x) (b.mem x)).mp (d x trivial)
  exact (Complex.pos_iff.mp ((g.property.1 x).inv.dotProduct_mulVec_pos
    (row_ne (a.differentiableAt (by simp)) w))).1

theorem trace_comp (d : A.RealCOn ∞ ψ univ) {u : ℝ → ℝ}
    (a : ContDiffAt ℝ 2 u (ψ x)) :
    traceLevi g (u ∘ ψ) x = deriv u (ψ x) * traceLevi g ψ x +
      deriv (deriv u) (ψ x) * firstTrace g x ψ := by
  have s : ContDiffAt ℝ 2 (ψ ∘ (b.coord x).symm) (b.coord x x) :=
    ((Atlas.realC_iff (b.admitted x) (b.mem x)).mp (d x trivial)).of_le (by simp)
  have e : (ψ ∘ (b.coord x).symm) (b.coord x x) = ψ x := congrArg ψ ((b.coord x).left_inv (b.mem x))
  have k := scalar_matrix s (q:=u) (by rw [e];exact a)
  rw [e] at k
  exact (congrArg (traceForm (g.val x)) k).trans (by rw [trace_add,trace_smul,trace_smul]; rfl)

end ANNS.ChapterIII.Ohsawa.Hartogs
