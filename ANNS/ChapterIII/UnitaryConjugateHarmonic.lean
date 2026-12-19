module

public import ANNS.ChapterIII.UnitaryConjugateInverse
public import ANNS.ChapterIII.UnitaryDualPresentation

/-! # ANNS III.2.124. Hodge symmetry for dual flat bundles as an anti-linear equivalence -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
open IsUnitaryFlat
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable (u : P.IsUnitaryFlat) (w : Q.IsUnitaryFlat) (h : P.Metric) (m : Q.Metric)


theorem conjugate_harmonic (hg : g.Kahler) (v : P.Form ⊤ p q)
    (hv : v ∈ harmonic g u.metric p q) :
    B.metricDual u.metric v ∈ harmonic g w.metric q p := by
  rw [kernel_iff g w.metric,flat_boxes g w hg]
  apply vanishes_locally g w.metric
  intro x
  obtain ⟨c,hc,ha,hb⟩ := B.simultaneous u w x
  let a : P.Inside ⊤ := ⟨c,le_top⟩
  refine ⟨B.inside a,hc,fun i ↦ ?_⟩
  have he := ((B.conjugate_at u.metric v (a := a) ha).box g (h := u.metric)
    (m := w.metric) ha hb) i
  rw [(kernel_iff g u.metric v).mp hv] at he
  exact he.trans (map_zero (cbar a.val.domain))

def conjugateHarmonic (hg : g.Kahler) (p q : ℕ) :
    harmonic g u.metric p q ≃ₗ⋆[ℂ] harmonic g w.metric q p where
  toFun v := ⟨B.metricDual u.metric v.val,B.conjugate_harmonic g u w hg _ v.property⟩
  invFun v := ⟨B.flip.metricDual w.metric v.val,B.flip.conjugate_harmonic g w u hg _ v.property⟩
  left_inv v := Subtype.ext (B.conjugate_twice g u w v.val)
  right_inv v := Subtype.ext (B.flip.conjugate_twice g w u v.val)
  map_add' v y := Subtype.ext (B.metricDual_add u.metric v.val y.val)
  map_smul' z v := Subtype.ext (B.metricDual_smul u.metric v.val z)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
