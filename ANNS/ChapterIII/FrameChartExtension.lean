module

public import ANNS.ChapterIII.FrameFormPull

/-! # ANNS III.2.100. The two extensions by zero in overlapping manifold charts coincide -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open Jacobian ChartScalarReconstruction ManifoldExteriorDerivative
open scoped Manifold

variable {D : Opens (H n)} {M : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    (c e : OpenPartialHomeomorph M (H n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ M)

include hc he in
theorem extend_change (h : Biholomorphic (e ∘ c.symm) (c ∘ e.symm) Ω D)
    (hΩ : (Ω : Set (H n)) ⊆ (c.symm.trans e).source)
    (hD : (D : Set (H n)) ⊆ (e.symm.trans c).source)
    (η : Field (Test D) n) :
    ChartTest.extend c (form k (pullTest h η)) = ChartTest.extend e (form k η) := by
  funext x
  by_cases hx : x ∈ c.symm '' (Ω : Set (H n))
  · obtain ⟨z,hz,rfl⟩ := hx
    have hz' := c.map_target (hΩ hz).1
    rw [← section_coordinate c hc (ChartTest.extend c (form k (pullTest h η))) hz',← section_coordinate c hc
      (ChartTest.extend e (form k η)) hz']
    unfold ChartScalarReconstruction.reconstruct
    rw [c.right_inv (hΩ hz).1,ChartTest.extend_coord c hc _ (hΩ hz).1,
      coordinate_transition c e hc he _ (hΩ hz),ChartTest.extend_coord e he _
        (show c.symm.trans e z ∈ e.target from e.map_source (hΩ hz).2),form_pull h η hz]
    rfl
  have h₁ : x ∉ c.symm '' tsupport (form k (pullTest h η)) :=
    fun h₀ ↦ hx (image_mono (support_form (d := k) (pullTest h η)).2 h₀)
  have h₂ : x ∉ e.symm '' tsupport (form k η) := by
    rintro ⟨y,hy,rfl⟩
    have hy' := (support_form (d := k) η).2 hy
    exact hx ⟨_,h.symm.map hy',c.left_inv (hD hy').2⟩
  rw [ChartTest.supported c _ h₁,ChartTest.supported e _ h₂]

end ANNS.ChapterIII.Bidegree.Frame
