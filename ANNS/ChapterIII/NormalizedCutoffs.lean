module

public import ANNS.ChapterIII.ChartSupports

/-! # ANNS III.2.22. Normalization with no restriction on dimensions of the components -/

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

variable {X Y : TopCat.{0}}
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

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

namespace Cutoffs

variable {P} {ι : Type} {Q : ι → Opens X} (w : P.Cutoffs Q)

def denominator (x : X) := ∑ j ∈ w.ref.finsupport x, w.w j x

theorem active (j : ι × P.Display) (x : X) :
    j ∈ w.ref.finsupport x ↔ w.w j x ≠ 0 := by
  rw [w.ref.mem_finsupport,← mem_support,w.supp]
  rfl

theorem positive (x : X) : 0 < w.denominator x := by
  obtain ⟨i,hi⟩ := w.ref.exists_pos (mem_univ x)
  have hm : i ∈ w.ref.finsupport x := (w.ref.mem_finsupport _).mpr hi.ne'
  exact Finset.sum_pos' (fun j _ ↦ w.nonneg j x)
    ⟨i,hm,lt_of_le_of_ne (w.nonneg i x) ((w.active i x).mp hm).symm⟩

theorem local_sum (x : X) :
    ∀ᶠ y in 𝓝 x, w.denominator y = ∑ j ∈ w.ref.fintsupport x, w.w j y := by
  filter_upwards [w.ref.eventually_finsupport_subset x] with y hy
  exact Finset.sum_subset hy fun j _ hj ↦ not_not.mp (mt (w.active j y).mpr hj)

theorem smooth_sum (a : P.Display) :
    ContDiffOn ℝ ∞ (w.denominator ∘ a.e.symm) a.domain := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  refine (ContDiffAt.sum (s := w.ref.fintsupport (a.e.symm z)) (fun j _ ↦
    (w.smooth j a).contDiffAt (a.domain.isOpen.mem_nhds hz))).congr_of_eventuallyEq ?_
  exact (a.e.continuousAt_symm hz.1).eventually (w.local_sum _)

def normWeight (j : ι × P.Display) (x : X) : ℝ := w.w j x / w.denominator x

theorem total (x : X) : ∑ j ∈ w.ref.finsupport x, w.normWeight j x = 1 := by
  simp only [normWeight,← Finset.sum_div]
  exact div_self (w.positive x).ne'

theorem vanish (j : ι × P.Display) (x : X) (h : j ∉ w.ref.finsupport x) :
    w.normWeight j x = 0 := by
  rw [normWeight,not_not.mp (mt (w.active _ _).mpr h),zero_div]

theorem smooth_weight (j : ι × P.Display) (a : P.Display) :
    ContDiffOn ℝ ∞ (w.normWeight j ∘ a.e.symm) a.domain :=
  (w.smooth j a).div (w.smooth_sum a) (fun _ _ ↦ (w.positive _).ne')

end Cutoffs


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
