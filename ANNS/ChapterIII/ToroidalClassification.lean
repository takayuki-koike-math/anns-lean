module

public import ANNS.ChapterIII.ToroidalLaw
public import ANNS.ChapterIII.ToroidalLineOf

/-! # ANNS III.2.202. Toroidal theta and wild groups for the surface Mθ of Theorem III.2.198 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


open Multipliers

variable {R : Windows a} {F : Factor (periods a θ)}

/-- A line bundle class represented by the exponentials of affine linear functions. -/
def ThetaLine (L : Lines R θ) : Prop :=
  ∃ F : Factor (periods a θ),F.IsTheta ∧ Presents F L

theorem theta_line_of_presentation {L : Lines R θ} (p : Presents F L) :
    ThetaLine L ↔ F.Linearizable := by
  constructor
  · rintro ⟨G,hG,q⟩
    exact ⟨G,hG,(classify p q).mp rfl⟩
  rintro ⟨G,hG,t⟩
  exact ⟨G,hG,presents_iff.mpr ((classify p (presentation R G)).mpr t)⟩

theorem theta_exp (R : Windows a) (s : Summand (periods a θ)) :
    ThetaLine (lineOf R s.factor) ↔ s.ConstantGauge :=
  (theta_line_of_presentation (presentation R s.factor)).trans s.factor_iff

def ThetaGroup (R : Windows a) (θ : ℝ) : Prop :=
  IsToroidal R θ ∧ ∀ L : Object (structureAtlas R θ) 1, ThetaLine (bundleClass L)

def WildGroup (R : Windows a) (θ : ℝ) : Prop :=
  IsToroidal R θ ∧ ∃ L : Object (structureAtlas R θ) 1, ¬ ThetaLine (bundleClass L)

theorem theta_objects (R : Windows a) (θ : ℝ) :
    (∀ L : Object (structureAtlas R θ) 1,ThetaLine (bundleClass L)) ↔ AllTheta a θ := by
  constructor
  · intro h F
    apply (theta_line_of_presentation (presentation R F)).mp
    exact Quotient.inductionOn (lineOf R F) h
  intro h L
  obtain ⟨F,hF⟩ := factor_exists (bundleClass L)
  exact (theta_line_of_presentation hF).mpr (h _)

theorem wild_objects (R : Windows a) (θ : ℝ) :
    (∃ L : Object (structureAtlas R θ) 1,¬ThetaLine (bundleClass L)) ↔ ¬AllTheta a θ := by
  rw [← theta_objects R θ,not_forall]

/-- ANNS Remark III.2.202. Both directions, for the original quotient
and the analytic line bundles of III.2.12–13. -/
theorem remark_2_202 (R : Windows a) (h : Irrational θ) :
    IsToroidal R θ ∧ (ThetaGroup R θ ↔ AsymptoticallyPositive θ) ∧
    (WildGroup R θ ↔ AsymptoticallyZero θ) := by
  have e := toroidal R h
  refine ⟨e,?_,?_⟩
  · rw [ThetaGroup,and_iff_right e,theta_objects,theta_iff R h,bound_phase_iff]
  rw [WildGroup,and_iff_right e,wild_objects,theta_iff R h,AsymptoticallyZero,and_iff_right h]

theorem remark_2_202_of_norm (ha : 1 < ‖a‖) (h : Irrational θ) :
    (ThetaGroup (BaseCurve.windows ha) θ ↔ AsymptoticallyPositive θ) ∧
    (WildGroup (BaseCurve.windows ha) θ ↔ AsymptoticallyZero θ) :=
  (remark_2_202 (BaseCurve.windows ha) h).2

theorem theta_for_positive (R : Windows a) (h : AsymptoticallyPositive θ) : ThetaGroup R θ :=
  (remark_2_202 R (positive_irrational h)).2.1.mpr h

theorem wild_for_zero (R : Windows a) (h : AsymptoticallyZero θ) : WildGroup R θ :=
  (remark_2_202 R h.1).2.2.mpr h

theorem theta_for_diophantine (R : Windows a) (h : ChapterI.Diophantine θ) : ThetaGroup R θ :=
  theta_for_positive R (positive_of_diophantine h)

end ANNS.ChapterIII.Kazama.Toroidal
