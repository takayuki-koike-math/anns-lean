module

public import ANNS.ChapterIII.RealRestriction

/-! # ANNS III.2.22. From one real form in coordinates to all smaller displays -/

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

open Bidegree.WithFrame.Connection

namespace Display

variable {P} (a b c : P.Display)

theorem pull_at (e : a.base ≤ b.base) (v : Local b.domain) (hx : x ∈ a.base) :
    evaluate a.domain (a.e x) (pull (a.substitution b e) v) =
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (evaluate b.domain (b.e x) v) := by
  refine ((a.substitution b e).pullForm_apply _ (a.to_domain hx)).trans ?_
  rw [show a.coords b (a.e x) = b.e x from congrArg b.e (a.e.left_inv (a.source hx))]

theorem pull_compose (e : a.base ≤ b.base) (f : b.base ≤ c.base) (v : Local c.domain) :
    pull (a.substitution c (e.trans f)) v =
      pull (a.substitution b e) (pull (b.substitution c f) v) := by
  apply Bidegree.evaluate_ext
  intro z hz
  have hx := a.from_domain hz
  have hj : Jacobian.hol (a.coords c) (a.e (a.e.symm z)) =
      Jacobian.hol (b.coords c) (b.e (a.e.symm z)) *
        Jacobian.hol (a.coords b) (a.e (a.e.symm z)) :=
    Tangent.jacobian_cocycle a.admitted b.admitted c.admitted (a.source hx) (b.source (e hx))
      (c.source (f (e hx)))
  rw [← a.e.right_inv hz.1,a.pull_at c (e.trans f) _ hx,a.pull_at b e _ hx,
    b.pull_at c f _ (e hx),
    hj,back_mul]

theorem pull_total (e : a.base ≤ b.base) {v : Local b.domain} (hv : v ∈ totalDegree b.domain k) :
    pull (a.substitution b e) v ∈ totalDegree a.domain k := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,hpq,h⟩ := h
    exact total_mem ((a.substitution b e).pullForm_type h) hpq
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

def realSection (v : Local a.domain) (hv : v ∈ totalDegree a.domain k)
    (hr : cbar a.domain v = v) : P.RealForms a.base k :=
  ⟨fun b ↦ pull (b.val.substitution a b.property) v,
    fun b c _ hc e ↦ b.pull_compose c a e hc v,
    fun b ↦ ⟨b.val.pull_total a b.property hv,by rw [← pull_bar,hr]⟩⟩

theorem convex_neighbourhood (P : Presentation A V r) (hx : x ∈ U) :
    ∃ a : P.Display, x ∈ a.base ∧ a.base ≤ U ∧ Convex ℝ (a.domain : Set (H a.dim)) := by
  obtain ⟨d,hd⟩ := P.displays_cover x
  let b := d.cut U
  have hb : x ∈ b.base := ⟨hd,hx⟩
  obtain ⟨ε,hε,hs⟩ := _root_.Metric.isOpen_iff.mp b.domain.isOpen _ (b.to_domain hb)
  let T : Opens X := ⟨b.e.source ∩ b.e ⁻¹' _root_.Metric.ball (b.e x) ε,
    b.e.isOpen_inter_preimage _root_.Metric.isOpen_ball⟩
  refine ⟨b.cut T,⟨hb,b.source hb,_root_.Metric.mem_ball_self hε⟩,
    (b.cut_le T).trans (d.cut_in U),?_⟩
  have he : ((b.cut T).domain : Set (H (b.cut T).dim)) = _root_.Metric.ball (b.e x) ε := by
    ext z
    constructor
    · intro hz
      have h : b.e (b.e.symm z) ∈ _root_.Metric.ball (b.e x) ε := hz.2.2.2
      rwa [b.e.right_inv hz.1] at h
    · intro hz
      have hu := hs hz
      exact ⟨hu.1,hu.2,b.source hu.2,show b.e (b.e.symm z) ∈ _root_.Metric.ball (b.e x) ε by rwa [b.e.right_inv hu.1]⟩
  rw [he]
  exact convex_ball _ _

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
