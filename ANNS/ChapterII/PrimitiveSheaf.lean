module

public import ANNS.ChapterII.PrimitivePointwise
public import ANNS.ChapterII.PrimitiveConstants
public import ANNS.ChapterII.PrimitiveNerve

/-! # ANNS II.3.84. The comparison with the sheaf of locally constant complex functions

The Cech target is the one used in II.3.79–81. The de Rham source is
the canonical identity line with its constructed atlas on the open union.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison

open OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat

variable (E : Type*) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M) (hU : Good U)

include hU in
omit [T2Space M] [SigmaCompactSpace M] in
theorem nativeGood (q : ℕ) (t : Fin (q+1) → κ) :
    (intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t) := by
  have he : (intersection U t : Set M) = ⋂ i, sets U (t i) := by ext x; simp [intersection,sets]
  change (intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t : Set M)
  rw [he]
  exact hU q t

abbrev ScalarForm := Form (cocycle M 1) (flat M 1) (atlas M 1 E) U
abbrev ScalarCycle := Cycle (cocycle M 1) (flat M 1) (atlas M 1 E) U
abbrev ScalarClass := formClass (cocycle M 1) (flat M 1) (atlas M 1 E) U
abbrev ScalarH (q : ℕ) := NativeOpenFlat.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) (ambient U) q
abbrev Functions := Cochain (atlas M 1 E) U 0 0
abbrev deriv := differential (atlas M 1 E)
  ((cocycle M 1).nativePrimalConnection (flat M 1) (atlas M 1 E)) U 0 0

def constantH (q : ℕ) :
    Hc (GX M ℂ) U q ≃+ ParallelCohomology (cocycle M 1) (flat M 1) (atlas M 1 E) U q :=
  (nerveEquiv hU.connected ℂ q).toAddEquiv.symm.trans ((underlying U q).symm.trans
    ((rankOneH U q).toAddEquiv.trans
      (constantsH (cocycle M 1) (flat M 1) (atlas M 1 E) U (transitions M 1)
        (nativeGood U hU) q).toAddEquiv))

/-- The good-cover comparison, in particular Example II.3.84 for q = 1. -/
def scalarComparison (q : ℕ) : ScalarH E U q ≃+ Hc (GX M ℂ) U q :=
  (comparison (cocycle M 1) (flat M 1) (atlas M 1 E) U (nativeGood U hU) q).toAddEquiv.trans
    (constantH E U hU q).symm

def example_3_84 : ScalarH E U 1 ≃+ Hc (GX M ℂ) U 1 := scalarComparison E U hU 1

def nativeCycle (z : cycles U ℂ 1) : ScalarCycle E U := by
  let b := rankOne U 1 z.val
  let e := constants (cocycle M 1) (flat M 1) (atlas M 1 E) U (transitions M 1) (nativeGood U hU)
  refine ⟨e 1 b,?_⟩
  change parallelCoboundary (cocycle M 1) (flat M 1) (atlas M 1 E) U 1 (e 1 b) = 0
  dsimp only [e,b]
  rw [← constants_d,← rankOne_d,show CechComplexCoefficients.differential (sets U) ℂ 1 z.val = 0
    from z.property,map_zero,map_zero]

theorem constantH_class (z : cycles U ℂ 1) :
    constantH E U hU 1 (cl _ (closed z)) =
      parallelClassOf (cocycle M 1) (flat M 1) (atlas M 1 E) U 1 (nativeCycle E U hU z) := by
  let w : Integral.CechComplexCoefficients.Cohomology (sets U) ℂ 1 := Submodule.Quotient.mk z
  change constantH E U hU 1 ((nerveEquiv hU.connected ℂ 1).toAddEquiv w) = _
  rw [constantH,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

theorem scalar_iff (a : ScalarForm E U) (z : cycles U ℂ 1) :
    example_3_84 E U hU (ScalarClass E U a) = cl _ (closed z) ↔
      ∃ f : Functions E U, deriv E U f = augmentation (atlas M 1 E) U 1 a.val ∧
        (nativeCycle E U hU z).val.val = -coboundary (atlas M 1 E) U 0 0 f := by
  rw [example_3_84,scalarComparison,AddEquiv.trans_apply,AddEquiv.symm_apply_eq,constantH_class]
  exact comparison_iff (cocycle M 1) (flat M 1) (atlas M 1 E) U (nativeGood U hU) a _

end ANNS.ChapterII.Primitive
