module

public import ANNS.ChapterIII.OhsawaEnergy

/-! # ANNS III.2.194. Pointwise norm square and its volume integral. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2680000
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

def normSq (v : Tests L.data p q) (x : X) : ℝ := (Hodge.point g h v.val v.val x).re

theorem normSq_nonneg (v : Tests L.data p q) (x : X) : 0 ≤ normSq g h v x := by
  rw [normSq,← atFibre_norm_sq]
  exact sq_nonneg _

theorem normSq_zero (v : Tests L.data p q) (hx : x ∉ support v) : normSq g h v x = 0 := by
  have e := not_not.mp (mt (support_point g h v x) hx)
  rw [normSq,← atFibre_norm_sq,e,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem normSq_convert (v : Tests (I₀).data p q) (u : Tests L.data p q) (hx : x ∈ U)
    (e : onOpen U (testAsForm u) =
      convertForm (oneFrame A U) F (onOpen U (testAsForm v))) :
    normSq g h u x = size L h F x * normSq g (unitMetric A) v x := by
  rw [normSq,normSq,point_frame F g h _ hx,point_frame (oneFrame A U) g _ _ hx,
    e,energy_convert _ _ _ _ hx,size_one A hx,one_mul]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem normSq_integrable [T2Space X] (v : Tests L.data p q) : Integrable (normSq g h v) (dV g) :=
  (point_integrable g h (u:=v.val) (v:=v.val) (Or.inl (test_compact v))).re

theorem normSq_integral [T2Space X] (v : Tests L.data p q) :
    ‖embed g h p q v‖ ^ 2 = ∫ x, normSq g h v x ∂dV g := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner,l2,
    ← integral_re (point_integrable g h (Or.inl (test_compact v)))]
  rfl

end ANNS.ChapterIII.Ohsawa

