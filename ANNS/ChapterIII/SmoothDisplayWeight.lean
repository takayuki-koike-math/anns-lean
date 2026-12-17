module

public import ANNS.ChapterIII.BundleMetric
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # ANNS III.2.20. Positive scalar cutoff with prescribed open support in a display -/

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

/-- The cutoffs need not sum to one. This permits the dimension to vary by component. -/
theorem smooth_weight {S : Set X} (ho : IsOpen S) (hs : closure S ⊆ a.base) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ support w = S ∧
      ∀ b : P.Display, ContDiffOn ℝ ∞ (w ∘ b.e.symm) b.domain := by
  have sub : S ⊆ a.base := subset_closure.trans hs
  obtain ⟨g,hg,hd,hr⟩ := (a.e.symm.isOpen_inter_preimage ho).exists_contDiff_support_eq
    (n := ⊤)
  let w (x : X) := if x ∈ a.base then g (a.e x) else 0
  have hw : support w = S := by
    ext x
    by_cases hx : x ∈ a.base
    · change (if x ∈ a.base then g (a.e x) else 0) ≠ 0 ↔ _
      rw [ite_eq_left hx,← mem_support,hg,mem_inter_iff,mem_preimage,
        a.e.left_inv (a.source hx)]
      exact and_iff_right (a.e.map_source (a.source hx))
    · simp [mem_support,w,hx,mt (fun h ↦ sub h) hx]
  refine ⟨w,fun x ↦ ?_,hw,?_⟩
  · dsimp [w]
    split
    · exact (hr (mem_range_self _)).1
    · exact le_rfl
  intro b y hy
  apply ContDiffAt.contDiffWithinAt
  have hb := b.e.continuousAt_symm hy.1
  by_cases ha : b.e.symm y ∈ a.base
  · have hba := b.analytic hy (good_chart a.admitted (a.source ha))
    refine (hd.contDiffAt.comp y (hba.restrictScalars (𝕜 := ℝ)).contDiffAt
      (n := ∞)).congr_of_eventuallyEq ?_
    filter_upwards [hb (a.base.isOpen.mem_nhds ha)] with z hz
    exact ite_eq_left hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hb (isClosed_closure.isOpen_compl.mem_nhds
      (show b.e.symm y ∈ (closure S)ᶜ from mt (fun h ↦ hs h) ha))] with z hz
    exact notMem_support.mp (show b.e.symm z ∉ support w by rw [hw]; exact mt (fun h ↦ subset_closure h) hz)

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
