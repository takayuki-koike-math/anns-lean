module

public import ANNS.ChapterIII.MassChange
public import ANNS.ChapterIII.TraceGreen

/-! # ANNS III.2.100. Smooth decreasing approximations on a single open neighborhood of an arbitrary compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

open Plurisubharmonic.Mollifier

theorem descent_near_compact {K : Set (H n)} (hu : Psh U u) (hc : IsCompact K)
    (hi : K ⊆ U) :
    ∃ V : Opens (H n),K ⊆ V ∧ V ≤ U ∧ ∃ G,Descent V u G := by
  obtain ⟨V,L,r,ho,hs,hk,hi',hr,h⟩ := Representation.room_compact hc U.isOpen hi
  have hg := approx_smooth (hu.mono hi') ho hk h hr
  exact ⟨⟨V,ho⟩,hs,(h.subset hr.le).trans hi',approx r u,
    fun j ↦ (hg j).1,fun j ↦ (hg j).2,
    fun y hy ↦ approx_decreasing hu ((h y hy).trans hi') hr,
    fun y hy ↦ approx_inf hu ((h y hy).trans hi') hr⟩

theorem Descent.mono {G : ℕ → H n → ℝ} (h : Descent U u G) (hi : V ≤ U) :
    Descent V u G :=
  ⟨fun j ↦ (h.differentiable j).mono hi,fun j ↦ (h.psh j).mono hi,
    fun _ hy ↦ h.anti _ (hi hy),fun _ hy ↦ h.inf (hi hy)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
