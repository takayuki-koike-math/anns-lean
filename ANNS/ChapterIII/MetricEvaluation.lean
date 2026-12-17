module

public import ANNS.ChapterIII.GlobalFundamental
public import ANNS.ChapterIII.NativeComplexDerivative

/-! # ANNS III.2.6, (140). Coefficients and evaluation in arbitrary tangent frames -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

/-- The two parts of (140) in the frame of any holomorphic coordinate system. -/
theorem formula_140 (a : Metric h) (c : OpenPartialHomeomorph X (H n)) (z : H n) :
    (∀ j k : Fin n, h.matrixIn a.val c z j k =
      OneOne.h (h.matrixIn a.val c z) (e j) (e k)) ∧
    (∀ u v : TC n, omega (read (h.exteriorIn a.form.val c z)) u v =
      I * ∑ j, ∑ k, h.matrixIn a.val c z j k *
      (dz u j * dzBar v k - dz v j * dzBar u k)) ∧
    realize11 (h.exteriorIn a.form.val c z) = NormalCoordinates.form (h.matrixIn a.val c) z := by
  change _ ∧ (∀ u v : TC n, omega (read (h.exteriorIn (fundamental a.val) c z)) u v = _) ∧
    realize11 (h.exteriorIn (fundamental a.val) c z) = _
  rw [h.exterior_fundamental,read_pp]
  exact ⟨fun j k ↦ (h_e _ j k).symm,formula_95 _,realize11_ppForm _ z⟩

theorem Metric.change (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    (hz : z ∈ (between c d).source) (u v : H n) :
    OneOne.h (h.matrixIn a.val c z) u v =
      OneOne.h (h.matrixIn a.val d (between c d z))
        (fderiv ℂ (between c d) z u) (fderiv ℂ (between c d) z v) := by
  rw [h.matrix_change a.val hc hd hz,h_pullMetric]

theorem Metric.volume (a : Metric h) (x : X) :
    riemannianVolume (a.val x) = (n.factorial:ℂ)⁻¹ • (a.form.val x ^ n) :=
  remark_1_25_volume (a.property.1 x)

theorem Metric.volume_in_frame (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    riemannianVolume (h.matrixIn a.val c z) =
      (n.factorial:ℂ)⁻¹ • (h.exteriorIn a.form.val c z ^ n) := by
  change _ = _ • (h.exteriorIn (fundamental a.val) c z ^ n)
  rw [h.exterior_fundamental]
  exact remark_1_25_volume (a.in_frame hc hz)

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
