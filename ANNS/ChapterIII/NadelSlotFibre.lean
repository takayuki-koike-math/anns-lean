module

public import ANNS.ChapterIII.NadelSlotDerivative

/-! # ANNS III.2.134. Evaluation of the scalar product rule in the test fibres -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
variable {U : Opens X} {χ : X → ℝ} {a : P.Inside ⊤}
variable {b : A.Pure k} (g : Fundamental.Metric b) (h : P.Metric)

theorem in_display_all (a : P.Inside ⊤) (ha : ∀ y,y ∈ a.val.base) {Q : X → Prop}
    (hQ : ∀ z : a.val.domain, Q (a.val.e.symm z)) (y : X) : Q y := by
  have hh := hQ ⟨a.val.e y,a.val.to_domain (ha y)⟩
  rwa [a.val.e.left_inv (a.val.source (ha y))] at hh

theorem Reads.coefficient {w : X → ℂ} {hw : P.SmoothOn ⊤ w}
    {v : Tests P a.val.dim 0} (hv : Reads hw a v) (ha : ∀ y,y ∈ a.val.base) :
    readCanonical g h a (testField g h v) = w := by
  funext y
  refine in_display_all a ha (Q := fun y ↦ readCanonical g h a (testField g h v) y = w y)
    (fun z ↦ ?_) y
  rw [readCanonical_at,testField,coefficientAt_apply,slot_values hw hv,
    map_smul,coord_unit,ite_eq_left rfl,smul_eq_mul,mul_one]

variable [T2Space X] {hχ : A.RealCOn ∞ χ univ} {ht : tsupport χ ⊆ U}
    {s : A.Ring U} {v u : Tests P a.val.dim 0}

theorem Reads.diff_field (hv : Reads (cut_smooth P hχ ht s) a v)
    (hu : Reads (of_cutoff P hχ) a u) (ha : ∀ y,y ∈ a.val.base) (y : X) :
    testField g h (testD P a.val.dim 0 v) y = Atlas.extend s y •
      testField g h (testD P a.val.dim 0 u) y := by
  refine in_display_all a ha (Q := fun y ↦ testField g h (testD P a.val.dim 0 v) y =
    Atlas.extend s y • testField g h (testD P a.val.dim 0 u) y) (fun z ↦ ?_) y
  rw [testField,testField,← map_smul,atFibre_eq_iff g h _ _ a z]
  exact (hv.dbar_cut (ht := ht) (hχ := hχ) hu z).trans (values_smul _ _ a z).symm

theorem Reads.diff_zero (hu : Reads (of_cutoff P hχ) a u) (ha : ∀ y,y ∈ a.val.base)
    {y : X} (he : ∀ᶠ w in 𝓝 y,χ w = 1) :
    testField g h (testD P a.val.dim 0 u) y = 0 := by
  refine in_display_all a ha (Q := fun y ↦ (∀ᶠ w in 𝓝 y,χ w = 1) →
    testField g h (testD P a.val.dim 0 u) y = 0) ?_ y he
  intro z hz
  exact (atFibre_vanish g h _ a z).mpr (hu.dbar_zero (hχ := hχ) z hz)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
