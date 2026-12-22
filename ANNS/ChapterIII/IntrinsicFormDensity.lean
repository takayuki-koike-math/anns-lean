module

public import ANNS.ChapterIII.BundleVolumeQuotient

/-! # ANNS III.2.105. The scalar top coefficient as a function, independent of coordinates and of the bundle frame -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}

theorem inside (P : Presentation A V r) (hx : x ∈ U) :
    ∃ a : P.Inside U,x ∈ a.val.base := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  exact ⟨⟨a.cut U,a.cut_in U⟩,ha,hx⟩

theorem compare (α : P.BaseForm U) (a c : P.Inside U)
    (ha : x ∈ a.val.base) (hc : x ∈ c.val.base) :
    localDensity g α a (a.val.e x) = localDensity g α c (c.val.e x) := by
  let e : P.Inside U := ⟨a.val.cut c.val.base,(a.val.cut_le _).trans a.property⟩
  have he : x ∈ e.val.base := ⟨ha,hc⟩
  have H (d : P.Inside U) (hd : e.val.base ≤ d.val.base) :
      localDensity g α e (e.val.e x) = localDensity g α d (d.val.e x) := by
    rw [density_change g α e d hd (e.val.to_domain he),Display.coords,
      Function.comp_apply,e.val.e.left_inv (e.val.source he)]
  exact (H a (a.val.cut_le c.val.base)).symm.trans (H c (a.val.cut_in c.val.base))

def value (g : Fundamental.Metric b) (α : P.BaseForm U) (y : X) : ℂ :=
  if h : y ∈ U then
    let a := (inside P h).choose
    localDensity g α a (a.val.e y)
  else 0

theorem value_eq (α : P.BaseForm U) (a : P.Inside U) (ha : x ∈ a.val.base) :
    value g α x = localDensity g α a (a.val.e x) := by
  rw [value,dite_eq_left (a.property ha)]
  exact compare g α _ _ (inside P (a.property ha)).choose_spec ha

theorem value_chart (α : P.BaseForm U) (a : P.Inside U) {z : H a.val.dim}
    (hz : z ∈ a.val.domain) :
    value g α (a.val.e.symm z) = localDensity g α a z := by
  rw [value_eq g α a (a.val.from_domain hz),a.val.e.right_inv hz.1]

theorem value_smooth (α : P.BaseForm U) (a : P.Inside U) :
    ContDiffOn ℝ ∞ (value g α ∘ a.val.e.symm) a.val.domain := by
  intro z hz
  have hs := (smooth_coordinate (α.val a) (density _)).contDiffAt
    (a.val.domain.isOpen.mem_nhds hz)
  have hm : FiberHodge.SmoothAt (a.val.baseMetric g).m z := (a.val.baseMetric g).smooth _ hz
  have he : (value g α ∘ a.val.e.symm) =ᶠ[𝓝 z] localDensity g α a :=
    (a.val.domain.isOpen.eventually_mem hz).mono fun _ h ↦ value_chart g α a h
  have H : ContDiffAt ℝ ∞ (localDensity g α a) z := by
    change ContDiffAt ℝ ∞ (fun w ↦ density a.val.dim (Bidegree.evaluate a.val.domain w (α.val a)) /
      ((a.val.baseMetric g).m w).det) z
    simp only [div_eq_mul_inv]
    exact hs.mul (hm.det.inv ((a.val.baseMetric g).pos _ hz).det_pos.ne')
  exact (H.congr_of_eventuallyEq he).contDiffWithinAt

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
