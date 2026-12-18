module

public import Oka.PrincipalPartsPolynomialOrder
public import Oka.PrincipalPartsFibreShort
public import Oka.LocalDimensionHilbert

/-! Geometric identification of the polynomial degree with the local support dimension, absolute and relative. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension HilbertSamuel
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

open AnalyticDimension

theorem absolute_dimension (m : Coherent X.R M) (x : X) :
    HilbertSamuel.dimension (absoluteLength M x) = localDim X.A (moduleSupport M) x :=
  LocalDimension.hilbert_dimension X.T X.atlas X.scalars (RingHom.ext X.reduce_constant) m x

theorem multiplicity_pos (m : Coherent X.R M) (x : X) :
    0 < HilbertSamuel.multiplicity (absoluteLength M x) ↔ x ∈ moduleSupport M :=
  (LocalDimension.hilbert_stalk X.T X.atlas X.scalars (RingHom.ext X.reduce_constant) m x).2

theorem relative_dimension (f : X ⟶ Y) (m : Coherent X.R M) (x : X) :
    HilbertSamuel.dimension (relativeLength f M x) =
      localDim X.A (moduleSupport M ∩ fibreSet f x) x := by
  rw [← dimension_cut (z := onFibre f (f.base x) x rfl) (fibre_isPullback f (f.base x)) rfl m]
  exact absolute_dimension (coherent_pull _ m) _

theorem relative_multiplicity_pos (f : X ⟶ Y) (m : Coherent X.R M) (x : X) :
    0 < HilbertSamuel.multiplicity (relativeLength f M x) ↔ x ∈ moduleSupport M := by
  have t := multiplicity_pos (coherent_pull (closedFibre f (f.base x)).inclusion m)
    (onFibre f (f.base x) x rfl)
  rw [support_pull _ m.1] at t
  exact t
end Oka.Grauert.AnalyticSpace.PrincipalParts
