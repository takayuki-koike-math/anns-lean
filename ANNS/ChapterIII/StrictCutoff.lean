module

public import ANNS.ChapterIII.StrictTube
public import ANNS.ChapterIII.OpenRealTest

/-! # ANNS III.2.85. Extending a smooth coordinate function near a point with compact support inside any prescribed open window. -/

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

open Plurisubharmonic.Strict

open Plurisubharmonic.Representation

theorem smooth_cutoff [T2Space X] (ha : A.Admits a) (hs : x ∈ a.e.source)
    (ho : IsOpen U) (hx : x ∈ U) {q : H a.dim → ℝ} (hq : ContDiff ℝ ∞ q) :
    ∃ r : X → ℝ,A.RealCOn ∞ r univ ∧ HasCompactSupport r ∧ tsupport r ⊆ U ∧
      (r ∘ a.e.symm) =ᶠ[𝓝 (a.e x)] q := by
  let Ω : Opens (H a.dim) := ⟨coordsOn a U,open_coords a ho⟩
  obtain ⟨ρ,hρ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (mem_coords hs hx))
  obtain ⟨ψ,_,he⟩ := bump (Ω := Ω) (isCompact_closedBall _ _) hK
  let r : X → ℝ := a.e.source.indicator (fun y ↦ ψ (a.e y) * q (a.e y))
  let K := a.e.symm '' tsupport ψ
  have ht : tsupport ψ ⊆ coordsOn a U := ψ.tsupport_subset
  have hk : IsCompact K := ψ.hasCompactSupport.image_of_continuousOn
    (a.e.continuousOn_symm.mono (fun _ hz ↦ (ht hz).1))
  have hi : K ⊆ a.e.source ∩ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨a.e.map_target (ht hz).1,(ht hz).2⟩
  have hr : tsupport r ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro y hy
    have hy' : y ∈ a.e.source := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    refine ⟨a.e y,subset_tsupport _ ?_,a.e.left_inv hy'⟩
    intro hh
    exact hy (by simp [r,hy',show ψ (a.e y) = 0 from hh])
  have hu (y : X) (hy : y ∈ a.e.source) :
      (r ∘ a.e.symm) =ᶠ[𝓝 (a.e y)] (fun z ↦ ψ z * q z) := by
    filter_upwards [a.e.open_target.mem_nhds (a.e.map_source hy)] with z hz
    simp [r,a.e.map_target hz,a.e.right_inv hz]
  refine ⟨r,?_,hk.of_isClosed_subset (isClosed_tsupport _) hr,
    hr.trans (hi.trans inter_subset_right),?_⟩
  · intro y _
    by_cases hy : y ∈ a.e.source
    · apply (realC_iff ha hy).mpr
      have hψ : ContDiff ℝ ∞ ψ := ψ.contDiff.of_le (by simp)
      exact (hψ.mul hq).contDiffAt.congr_of_eventuallyEq (hu y hy)
    have hn : y ∉ tsupport r := fun h ↦ hy (hi (hr h)).1
    unfold RealCAt RealCIn
    apply (contDiffAt_const (𝕜 := ℝ) (c := (0:ℝ))).congr_of_eventuallyEq
    exact ((A.chart y).e.tendsto_symm (A.mem y)).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hn)
  apply (hu x hs).trans
  filter_upwards [closedBall_mem_nhds (a.e x) hρ] with z hz
  simp [he z hz]

end Atlas

end ANNS.ChapterIII.ComplexGeometry
