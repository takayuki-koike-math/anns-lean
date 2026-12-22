module

public import ANNS.ChapterIII.OhsawaQuotient

/-! # ANNS III.2.194. Exact comparison of the error of the quotient with the correction on the plateau. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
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
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L
variable (g : Fundamental.Metric b) (h : L.data.Metric) (k : N.data.Metric)
variable {s : X → ℝ} {t : ℝ} (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0)
    (ht : 0 < t)
variable {F g h} (D : Prepared L h F g s t c W)
    {ρ : ℝ}

def density (g : Fundamental.Metric b) (v : ScalarHol A U p) :=
  energy (oneFrame A U) g v.val

variable [CompactSpace X]

theorem density_cut (v : ScalarHol A U p) (hx : x ∈ U) (e : 2*t ≤ s x) :
    normSq g (unitMetric A) (asTest (truncate d z ht v.val)) x = density g v x := by
  rw [normSq,point_frame (oneFrame A U) g _ _ hx,asTest_form,size_one _ hx,
    one_mul,density,energy,energy,coeff_truncate d z ht _ _ hx e]

variable [T2Space X]

theorem normSq_difference (v : ScalarHol A U p) (j : ℕ) (w : (E j).data.Kernel ⊤ p)
    (hx : x ∈ W) :
    normSq g (powerMetric L h j)
      (asTest (truncate d z D.positive (liftPower F j v).val - w.val)) x =
      density g (v - divide F j w) x := by
  have a := D.inside hx
  rw [normSq,point_frame (powerFrame F j) g _ _ a,asTest_form,size_power _ _ j a,
    D.unit x hx,one_pow,one_mul,map_sub,density,energy,energy,
    Submodule.coe_sub,coeff_sub,coeff_sub,coeff_truncate d z D.positive _ _ a (D.far x hx).le,
    coeff_divide F j _ a]
  have e : coeff (powerFrame F j) b (liftPower F j v).val x =
      coeff (oneFrame A U) b v.val x := coeff_convert _ _ _ a
  rw [e]

variable [MeasurableSpace X] [BorelSpace X]

theorem density_integrable (v : ScalarHol A U p) (l : W ≤ U) (e : ∀ x ∈ W, 2*t ≤ s x)
    (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0) (ht : 0 < t) :
    IntegrableOn (density g v) (W : Set X) (dV g) := by
  apply (normSq_integrable g (unitMetric A) (asTest (truncate d z ht v.val))).integrableOn.congr_fun
    _ W.isOpen.measurableSet
  exact fun x hx => density_cut d z ht v (l hx) (e x hx)

theorem difference_bound (v : ScalarHol A U p) (j : ℕ) (w : (E j).data.Kernel ⊤ p) :
    (∫ x in (W : Set X), density g (v - divide F j w) x ∂dV g) ≤
      ‖embed g (powerMetric L h j) p 0
        (asTest (truncate d z D.positive (liftPower F j v).val - w.val))‖ ^ 2 := by
  rw [normSq_integral]
  refine le_trans (le_of_eq (setIntegral_congr_fun W.isOpen.measurableSet
    (fun x hx => (normSq_difference d z D v j w hx).symm))) ?_
  exact setIntegral_le_integral (normSq_integrable _ _ _) (ae_of_all _ (normSq_nonneg _ _ _))

end ANNS.ChapterIII.Ohsawa
