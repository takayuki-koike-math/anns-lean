module

public import ANNS.ChapterIII.SerreSheafGroup
public import ANNS.ChapterIII.SerreDolbeaultIso
public import ANNS.ChapterIII.SerreMetricExistence

/-! # ANNS III.2.121. From the smooth Dolbeault quotient topology to the natural topology of II.3.61 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

variable {M N : Coefficients A}
variable [T2Space X] [CompactSpace X]
variable (b : A.Pure n) {E : Object A r} {F : Object A s}

def comparison (C : E.data.Encoding F.data p) (e : M ≅ F.sheaf) (q : ℕ) :
    Dol E.data p q ≃ₗ[ℂ] Group A M q :=
  (show Dol E.data p q ≃ₗ[ℂ] Group A F.sheaf q from sheafComparison b C q).trans
    (Group.change (A := A) q e.symm)

include b in
theorem comparison_finite (C : E.data.Encoding F.data p) (e : M ≅ F.sheaf) (q : ℕ) :
    FiniteDimensional ℂ (Group A M q) := by
  have := finiteDol b C q
  exact Module.Finite.equiv (comparison b C e q)

def topComparison (C : E.data.Encoding F.data p) (e : M ≅ F.sheaf)
    (D : FormTopology.Cover E.data) (q : ℕ) :
    D.topDol p q ≃L[ℂ] Group A M q := by
  have := finiteTop b C D q
  have := hausdorffTop b C D q
  have := comparison_finite b C e q
  exact ((D.algebraic p q).trans (comparison b C e q)).toContinuousLinearEquiv

theorem topComparison_apply (C : E.data.Encoding F.data p) (e : M ≅ F.sheaf)
    (D : FormTopology.Cover E.data) (q : ℕ) (u : D.topDol p q) :
    topComparison b C e D q u = comparison b C e q (D.algebraic p q u) := rfl

end Serre

end ANNS.ChapterIII.ComplexGeometry
