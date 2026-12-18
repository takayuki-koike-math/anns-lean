module

public import Oka.NormalizeScalarAt
public import Oka.NormalizeTransport

/-! Actual direct-image stalk as the integral closure of the base stalk in its total ring of fractions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

abbrev baseStalk (A : Functions X) (p : X) := stalk A.R p

abbrev imageStalk (A : Functions X) (p : X) := stalk (imageRing A) p

scoped instance commBase (A : Functions X) (p : X) : CommRing (baseStalk A p) :=
  StalkRing.ring A.trivialThickening p

scoped instance commImage (A : Functions X) (p : X) : CommRing (imageStalk A p) :=
  { (inferInstance : Ring (stalk (imageRing A) p)) with
    mul_comm := by
      intro x y
      obtain ⟨U,h,s,t,rfl,rfl⟩ := StalkRing.pair x y
      rw [← map_mul,← map_mul]
      apply congrArg
      apply image_ext
      intro w
      rw [map_mul,map_mul,mul_comm] }

scoped instance imageAlgebra (A : Functions X) (p : X) :
    Algebra (baseStalk A p) (imageStalk A p) :=
  (scalarAt A p).toAlgebra

theorem scalarAt_eq (r : baseStalk A p) :
    algebraMap (baseStalk A p) (imageStalk A p) r = scalarAt A p r := rfl

variable [FiniteDimensional ℂ V] (m : Model A Z u v p) (a : Atlas A)

def Model.closureComparison : imageStalk A p ≃+* Closure (baseStalk A p) :=
  (m.imageEquiv a).trans ((Third.normalizationEquiv m.atPoint.analytic).toRingEquiv.trans
    (closureEquiv (R := baseStalk A p) m.baseEquiv).symm)

theorem Model.closure_scalar (r : baseStalk A p) :
    m.closureComparison a (scalarAt A p r) = algebraMap _ (Closure (baseStalk A p)) r := by
  apply (closureEquiv (R := baseStalk A p) m.baseEquiv).injective
  rw [closureEquiv_scalar, Model.closureComparison,RingEquiv.trans_apply,RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply,m.scalar]
  exact (Third.normalizationEquiv m.atPoint.analytic).commutes _

/-- Integral closure inside the intrinsic total quotient ring. -/
def Model.normalizationEquiv :
    imageStalk A p ≃ₐ[baseStalk A p] Closure (baseStalk A p) :=
  AlgEquiv.ofRingEquiv (f := m.closureComparison a) (m.closure_scalar a)
end Oka.Grauert.Normalize
