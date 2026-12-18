module

public import ANNS.ChapterIII.PshBallMaximum
public import ANNS.ChapterIII.PshOpenAtlas

/-! # ANNS III.2.90. The local and connected maximum principles for a complex manifold. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

theorem PshAt.local_maximum (h : A.PshAt u x) (hm : IsLocalMax u x) :
    ∀ᶠ y in 𝓝 x,u y = u x := by
  obtain ⟨S,ho,hx,hp⟩ := h
  let a := A.chart x
  have hmax : IsLocalMax (u ∘ a.e.symm) (a.e x) := by
    filter_upwards [(a.e.tendsto_symm (A.mem x)).eventually hm] with z hz
    simpa only [Function.comp_apply,a.e.left_inv (A.mem x)] using hz
  have h' := hp.local_maximum (ho.mem_nhds hx) hmax
  filter_upwards [(a.e.continuousAt (A.mem x)).eventually h',a.e.eventually_left_inverse
    (A.mem x)] with z hz hz'
  change u (a.e.symm (a.e z)) = u (a.e.symm (a.e x)) at hz
  rwa [hz',a.e.left_inv (A.mem x)] at hz

theorem propagate_peak {M : WithBot ℝ} (hc : IsPreconnected U)
    (hu : ∀ y ∈ U,UpperSemicontinuousAt u y)
    (hp : ∀ y ∈ U,u y = M → ∀ᶠ z in 𝓝 y,u z = M)
    (hm : ∀ y ∈ U,u y ≤ M) (hx : x ∈ U) (he : u x = M) :
    ∀ y ∈ U,u y = M := by
  let S := {z | u z = M}
  have hs : U ⊆ interior S := by
    refine hc.subset_of_closure_inter_subset isOpen_interior
      ⟨x,hx,mem_interior_iff_mem_nhds.mpr (hp x hx he)⟩ ?_
    rintro y ⟨hy,hy'⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply hp y hy'
    refine le_antisymm (hm y hy') (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨z,hz,hz'⟩ := (mem_closure_iff_frequently.mp hy).and_eventually (hu y hy' M hlt)
      |>.exists
    exact hz'.ne (interior_subset hz)
  exact fun _ hy ↦ interior_subset (hs hy)

theorem PshOn.maximum (h : A.PshOn u U) (ho : IsOpen U) (hc : IsPreconnected U)
    {M : WithBot ℝ} (hm : ∀ y ∈ U,u y ≤ M) (hx : x ∈ U) (he : u x = M) :
    ∀ y ∈ U,u y = M := by
  refine propagate_peak hc (fun y hy ↦ (h y hy).upper) ?_ hm hx he
  intro y hy he'
  have h' : IsLocalMax u y := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact (hm z hz).trans_eq he'.symm
  exact ((h y hy).local_maximum h').mono fun _ hz ↦ hz.trans he'

end Atlas

end ANNS.ChapterIII.ComplexGeometry
