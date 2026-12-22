module

public import ANNSUedaBridge.TensorLimit
public import ANNSUedaBridge.SparseTaylor

/-! # ANNS IV.3.4. Matching (288) with the degree-mn coefficient on every analytic representative. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

variable [Countable P.I] (v : BaseBasis P l)

variable (hm : 0 < m) (t : Trivializes P u m)
variable [CompactSpace X] [ConnectedSpace X]
variable (ord : addOrderOf (line P) = m) {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
open scoped TensorProduct

/-- Completion in the scalar coordinate of (288). -/
def formula_288 (v : BaseBasis P l) (hm : 0 < m) (t : Trivializes P u m)
    (h : P.IsUnitaryFlat) (ord : addOrderOf (line P) = m) (k : Elliptic.CanonicalZero b) :
    Germ P →L[ℂ] (ℕ → ℂ) :=
  (PowerGerm.formal hm).comp (seriesIso P u l v hm t h ord k).symm.toContinuousLinearMap

theorem formula_288_apply (x : PowerGerm.O hm) :
    formula_288 P u l v hm t h ord k (seriesIso P u l v hm t h ord k x) =
      PowerGerm.formal hm x := by
  change PowerGerm.formal hm ((seriesIso P u l v hm t h ord k).symm
    (seriesIso P u l v hm t h ord k x)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem formula_288_inverse (i : ℕ) (x : HOne P (stageDisc i)) :
    (seriesIso P u l v hm t h ord k).symm (germ P i x) =
    PowerGerm.ofDisc hm i ((periodic P u l v hm t h ord k i).symm x) := by
  apply (seriesIso P u l v hm t h ord k).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have e := Sequence.cofinalIso_apply (A:=PowerGerm.discs hm) (B:=system P)
    (periodic P u l v hm t h ord k) (periodic_move P u h l v hm t ord k) i
    ((periodic P u l v hm t h ord k i).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at e
  exact e.symm

/-- Reading the n-th coefficient of the series amounts to taking the
actual base-cohomology coefficient of fiber degree m*n in III.2.209. -/
theorem formula_288_coefficient (i : ℕ) (x : HOne P (stageDisc i)) (n : ℕ) :
    formula_288 P u l v hm t h ord k (germ P i x) n =
      v.basis (baseCoeff P u h (radial i) p l x
        (Overlap.untwisted_period (t.normalized p h) (dvd_mul_right (m:ℤ) (n:ℤ)))) := by
  let _ := oneTopology P (stageDisc i)
  change PowerGerm.coefficient hm n
    ((seriesIso P u l v hm t h ord k).symm (germ P i x)) = _
  rw [formula_288_inverse,PowerGerm.coefficient_apply]
  refine (PowerGerm.coefficient_power hm (radial i) (PowerGerm.isRadial hm i) _ n).symm.trans ?_
  exact periodicIso_symm P u h (radial i) p l v hm t ord k x (dvd_mul_right (m:ℤ) (n:ℤ))

theorem formula_288_proper :
    Injective (formula_288 P u l v hm t h ord k) ∧
      PowerGerm.factorial ∉ range (formula_288 P u l v hm t h ord k) :=
  ⟨(PowerGerm.injective hm).comp (seriesIso P u l v hm t h ord k).symm.injective,
    fun ⟨_,e⟩ => PowerGerm.factorial_not_mem hm ⟨_,e⟩⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
