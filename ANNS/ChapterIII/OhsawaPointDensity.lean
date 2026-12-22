module

public import ANNS.ChapterIII.OhsawaLocalTop

/-! # ANNS III.2.194. Comparing the intrinsic squared norm and local coefficients at every point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2940000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
variable {a : OpenPartialHomeomorph X (H n)} (ha : A.Admits ⟨n,a⟩)
    (g : Fundamental.Metric b) (v : ScalarHol A U n)

variable [T2Space X] [CompactSpace X]

omit [CompactSpace X] in
theorem point_cutoff (hx : x ∈ U) :
    ∃ r : X → ℝ, A.RealCOn ∞ r univ ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, r z = 0) ∧ r x = 1 := by
  obtain ⟨r,d,_,k,e⟩ := Atlas.smooth_cutoff (A.admits_chart x) (A.mem x) U.isOpen hx
    (contDiff_const (c := (1 : ℝ)))
  refine ⟨r,d,fun y hy => notMem_tsupport_iff_eventuallyEq.mp (mt (@k y) hy),?_⟩
  have t := e.self_of_nhds
  simpa only [Function.comp_apply,(A.chart x).e.left_inv (A.mem x)] using t

theorem point_density (w : chartSet ha U) :
    factor g a w * density g v (a.symm w) = 2 ^ n * ‖localTop ha v w‖ ^ 2 := by
  have hx : a.symm w ∈ U := w.property.2.2
  obtain ⟨r,d,k,e⟩ := point_cutoff (A:=A) hx
  let u := asTest (cut d k v.val)
  have m : normSq g (unitMetric A) u (a.symm w) = density g v (a.symm w) := by
    rw [normSq,point_frame (oneFrame A U) g _ _ hx,size_one A hx,one_mul]
    unfold u
    rw [asTest_form,density,energy,energy,coeff,coeff,
      read_cut _ _ _ _ _ _ (b.mem _) hx,e,Complex.ofReal_one,one_smul]
  have q : topCoeff ha u U w = localTop ha v w := by
    let d' := unitChart ha U
    have hw : a.symm w ∈ d'.val.base := d'.val.from_domain w.property
    have z := read_cut (oneFrame A U) d k v.val ⟨n,a⟩ ha (a.map_target w.property.1) hx
    rw [e,Complex.ofReal_one,one_smul,readForm,readForm,
      Form.point_eq _ d'.val d'.property hw,Form.point_eq _ d'.val d'.property hw,Display.atPoint,
      Display.atPoint,show d'.val.e (a.symm w) = w.val from a.right_inv w.property.1] at z
    rw [topCoeff_read,localTop_point,readForm,Form.point_eq _ d'.val d'.property hw,
      Display.atPoint,show d'.val.e (a.symm w) = w.val from a.right_inv w.property.1,← z]
    rfl
  exact (congrArg (factor g a w * ·) m.symm).trans
    ((topCoeff_density ha g u w).trans (by rw [q]))

end ANNS.ChapterIII.Ohsawa
