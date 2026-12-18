module

public import Oka.TopDegreeCompactFree
public import Oka.PrincipalPartsPolynomialFree

/-! Rationality, uniform polynomiality and the freeness test via cohomology of infinitesimal fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension PrincipalParts LocalRank HilbertSamuel
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem thick_series (q : ℕ) (y : Y) (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    HasSeries (embeddingDimension y) (thickDimension f M q y) := by
  rw [thick_actual h m q y b]
  exact (absolute_profile (on_support f h m q)).series y

theorem thick_polynomial (q : ℕ) {K : Set Y} (c : IsCompact K) :
    ∃ (k : ℕ) (V : Opens Y), K ⊆ V ∧ ∀ y ∈ V,
      Bounded X.A (moduleSupport M ∩ Fiber f.base y) q →
        ∀ n ≥ k, (poly (thickDimension f M q y)).eval (n : ℚ) =
          (thickDimension f M q y n : ℚ) := by
  obtain ⟨k,V,i,t⟩ := (absolute_profile (on_support f h m q)).polynomial c
  refine ⟨k,V,i,fun y l b => ?_⟩
  rw [thick_actual h m q y b]
  exact t y l

theorem thick_polynomial_free (q : ℕ) (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    FreeNear ((image f q).obj M) y (Cohomology.dimension f M q y) ↔
      Proportional (thickDimension f M q y) (ring y) := by
  rw [thick_actual h m q y b,rank h m b]
  exact free_iff_polynomial (on_support f h m q) y

theorem thick_polynomial_flat (q : ℕ) (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    LocalRank.FlatAt Y.T Y.scalars ((image f q).obj M) y ↔
      poly (thickDimension f M q y) =
        Polynomial.C (Cohomology.dimension f M q y : ℚ) * poly (ring y) := by
  rw [← thick_first h m b]
  change _ ↔ Proportional _ _
  rw [← thick_polynomial_free h m q y b,rank h m b]
  exact flat_size Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant) (on_support f h m q)
end Oka.Grauert.AnalyticSpace.TopDegree
