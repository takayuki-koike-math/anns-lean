module

public import ANNS.ChapterI.EllipticSectionTests
public import ANNS.ChapterI.EllipticWeakEnergy

/-! # Local pairings in an equivalent Hilbert metric

The formula is required only for the second argument supported inside an interior compact set. No density matrix is postulated outside that window.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

def frameComponent (j : C.Index) (D : Chart n → Fin r → Fin r → ℂ)
    (s : C.compatible) (a : Fin r) (y : Chart n) :=
  packMatrix r (D y) (C.coordinateValue s j y) a

def FrameFormula (j : C.Index) (U : Set (Chart n)) (D : Chart n → Fin r → Fin r → ℂ) : Prop :=
  ∀ K ⊆ U,IsCompact K → ∀ s f : C.compatible, C.InChart j K f →
    inner ℂ (e (C.sobolevInclusion P 0 s)) (e (C.sobolevInclusion P 0 f)) =
    ∑ a,testPair (C.frameComponent j D s a) (fun y ↦ C.coordinateValue f j y a)

def HasFrameFormula : Prop :=
  ∀ (i : P.Index) x, x ∈ C.weightWindow P i →
    ∃ U : Set (Chart n),IsOpen U ∧ x ∈ U ∧ U ⊆ C.weightWindow P i ∧
      ∃ D,FrameWeight U D ∧ C.FrameFormula P e (P.chart i) U D

variable {m : ℕ} (Q : C.DifferentialOperator m)
    {U K : Set (Chart n)} {ψ : Fin r → ℕ → Chart n → ℂ}

theorem test_output_coordinate (j : C.Index) (t : ℕ)
    (hk : K ⊆ (C.chart j).target) (hs : ∀ b,tsupport (ψ b t) ⊆ K)
    (f : C.compatible) (he : ∀ a,(fun y ↦ C.coordinateValue f j y a) = ψ a t) (a : Fin r) :
    (fun y ↦ C.coordinateValue (Q.map f) j y a) =
      operatorFamily (Q.coefficients j) ψ a t := by
  funext y
  by_cases hy : y ∈ (C.chart j).target
  · rw [Q.expression _ _ _ hy]
    have h : C.coordinateValue f j = fun y b ↦ ψ b t y :=
      funext fun z ↦ funext fun b ↦ congrFun (he b) z
    rw [h]
    rfl
  · rw [operatorFamily_support _ hs a y (fun h ↦ hy (hk h))]
    exact ((Q.map f).val j a).property.2 _ hy

end ANNS.SmoothBundle.CoordinateCover
