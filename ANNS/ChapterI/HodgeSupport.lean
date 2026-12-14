module

public import ANNS.ChapterI.HodgeBundleOperators
public import ANNS.ChapterI.EllipticTestOn

/-! # All rectangular operators preserve support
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

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup


namespace Operator

variable {A} (P : Operator A p q m)

theorem local_zero (s : Forms A p) {x : M}
    (hs : ∀ᶠ z in 𝓝 x,(A.formCover (Fin p)).glue s z = 0) :
    (A.formCover (Fin q)).glue (P.map s) x = 0 := by
  let C := A.formCover (Fin p)
  let D := A.formCover (Fin q)
  obtain ⟨j,hj⟩ := C.covers x
  let y := A.chart j x
  have hy := (A.chart j).map_source hj
  have ht : Tendsto (A.chart j).symm (𝓝 y) (𝓝 x) := by
    simpa only [y,(A.chart j).left_inv hj] using ((A.chart j).symm.continuousAt hy).tendsto
  have hz : y ∉ tsupport (C.coordinateValue s j) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [ht.eventually hs,(A.chart j).open_target.mem_nhds hy] with z hz hu
    have he := C.coordinate_glue s j hu
    rw [hz,map_zero] at he
    exact he.symm
  have he : D.coordinateValue (P.map s) j y = 0 :=
    (P.apply s j hy).trans (image_eq_zero_of_notMem_tsupport
      (fun h ↦ hz ((P.matrix j).support _ h)))
  rw [D.glue_eq _ j hj]
  change (D.trivialization j).symmₗ ℂ x (D.coordinateValue (P.map s) j y) = 0
  rw [he,map_zero]

theorem test [T2Space M] {s : Forms A p} {U : Set M}
    (hs : (A.formCover (Fin p)).TestOn U s) :
    (A.formCover (Fin q)).TestOn U (P.map s) := by
  obtain ⟨K,hK,h1,h2⟩ := hs
  refine ⟨K,hK,h1,?_⟩
  intro x hx
  apply P.local_zero
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact h2 y hy

end Operator

end ANNS.Hodge
