module

public import ANNS.ChapterIII.MetricEvaluation
public import ANNS.ChapterIII.ExteriorMetricPull

/-! # ANNS III.2.6. Closedness of the fundamental form and its independence of charts -/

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

def PositiveForm.ClosedAt (w : PositiveForm h) (x : X) : Prop :=
  ∀ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ → x ∈ c.source →
    extDeriv (fun z ↦ realize11 (h.exteriorIn w.val c z)) (c x) = 0

def PositiveForm.Kahler (w : PositiveForm h) : Prop := ∀ x, w.ClosedAt x

def Metric.ClosedAt (a : Metric h) : X → Prop := a.form.ClosedAt

def Metric.Kahler (a : Metric h) : Prop := a.form.Kahler

theorem PositiveForm.kahler_iff (w : PositiveForm h) :
    w.Kahler ↔ w.metric.Kahler := by
  change _ ↔ PositiveForm.Kahler (remark_2_6 h ((remark_2_6 h).symm w))
  rw [Equiv.apply_symm_apply]

theorem Metric.d_change (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    (hx : x ∈ c.source) (hy : x ∈ d.source) :
    extDeriv (NormalCoordinates.form (h.matrixIn a.val c)) (c x) = 0 ↔
      extDeriv (NormalCoordinates.form (h.matrixIn a.val d)) (d x) = 0 := by
  have hs := a.property.2 d hd _ (d.map_source hy)
  rw [← trans_at hx d] at hs ⊢
  have hz := at_point hx hy
  have ht : NormalCoordinates.form (h.matrixIn a.val c) =ᶠ[𝓝 (c x)]
      NormalCoordinates.form (pullMetric (h.matrixIn a.val d) (between c d)) := by
    filter_upwards [h.matrix_near a.val hc hd hz] with y he
    rw [← realize11_ppForm,← realize11_ppForm,he]
  rw [ht.extDeriv_eq]
  exact closed_pull_iff hs (transition hc hd) hz

theorem Metric.closed_iff (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hx : x ∈ c.source) :
    a.ClosedAt x ↔ extDeriv (NormalCoordinates.form (h.matrixIn a.val c)) (c x) = 0 := by
  have hw (e : OpenPartialHomeomorph X (H n)) :
      (fun z ↦ realize11 (h.exteriorIn a.form.val e z)) = NormalCoordinates.form (h.matrixIn a.val e) :=
    funext fun z ↦ (formula_140 a e z).2.2
  constructor
  · intro ha
    rw [← hw]
    exact ha c hc hx
  · intro ha d hd hy
    rw [hw]
    exact (a.d_change hc hd hx hy).mp ha

theorem Metric.at_point_iff (a : Metric h) (x : X) :
    a.ClosedAt x ↔
      extDeriv (NormalCoordinates.form (h.matrixIn a.val (h.coord x))) (h.coord x x) = 0 :=
  a.closed_iff (h.admitted x) (h.mem x)

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
