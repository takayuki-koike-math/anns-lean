module

public import Oka.TopDegreeRestriction
public import Oka.ExceptionalStalks
public import Oka.FibreDimensionJumpBound
public import Oka.AnalyticDimensionSelection

/-! The top global group splits as a product of finite-dimensional stalks over the analytic jump set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
open FibreDimension
variable (i : moduleSupport ((image f q).obj M) ⊆ E) (t : Remmert.Isolated E)

def productEquiv :
    ↥(Cohomology.H X M q) ≃ₗ[ℂ] (∀ p : E, G Y.scalars ((image f q).obj M) p.val) :=
  (leray S h m q).trans (Exceptional.sections Y.scalars i t)

include h m i t in
theorem finite_stalk (y : Y) : FiniteDimensional ℂ (G Y.scalars ((image f q).obj M) y) :=
  Exceptional.finite Y.scalars Y.T Y.atlas (RingHom.ext Y.reduce_constant)
    (on_support f h m q) y ((t y).mono fun _ e a => e (i a))

include h m
theorem discrete_jump (b : Bounded X.A (moduleSupport M) q) :
    Remmert.Isolated (jumpOn f (moduleSupport M) q) := by
  have a := FibreDimension.support_analytic h m q
  apply Leray.isolated_of a.closed
  apply zero_discrete Y.atlas a
  exact jumpOn_bound (support_analytic_thickening X.T X.atlas m) h (by rwa [zero_add])

def jumpProduct (b : Bounded X.A (moduleSupport M) q) :
    ↥(Cohomology.H X M q) ≃ₗ[ℂ] (∀ p : jumpOn f (moduleSupport M) q,
      G Y.scalars ((image f q).obj M) p.val) :=
  productEquiv S h m (support_bound h m q) (discrete_jump h m b)

include S i t in
theorem product_rank (k : E.Finite) :
    let _ := k.fintype
    Module.finrank ℂ ↥(Cohomology.H X M q) =
      ∑ y : E, Module.finrank ℂ (G Y.scalars ((image f q).obj M) y.val) := by
  let _ := k.fintype
  have (y : E) := finite_stalk h m i t y.val
  exact (productEquiv S h m i t).finrank_eq.trans (Module.finrank_pi_fintype ℂ)
end Oka.Grauert.AnalyticSpace.TopDegree
