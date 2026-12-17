module

public import ANNS.ChapterIII.WeightedPair

/-! # ANNS III.2.20. Smoothness at the boundary of each frame domain -/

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

namespace Weights

open scoped ComplexOrder ComplexConjugate

variable {P} (w : P.Weights)

theorem smooth_term (a b : P.Display) (i j : Fin r) {y : H b.dim} (hy : y ∈ b.domain) :
    ContDiffAt ℝ ∞ (fun z ↦ w.term a (b.e.symm z) (b.basisVector (b.e.symm z) i)
      (b.basisVector (b.e.symm z) j)) y := by
  by_cases ha : b.e.symm y ∈ a.base
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((w.smooth a b).contDiffAt (b.domain.isOpen.mem_nhds hy))).mul
        (a.euclidean_smooth b hy ha i j)
  · have he : b.e.symm y ∉ tsupport (w.w a) := mt (fun h ↦ w.sub a h) ha
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [b.e.continuousAt_symm hy.1
      ((isClosed_tsupport _).isOpen_compl.mem_nhds he)] with z hz
    have hzero : w.w a (b.e.symm z) = 0 := notMem_support.mp
      (mt (fun h ↦ subset_closure h) hz)
    simp only [term_eval,hzero,Complex.ofReal_zero,zero_mul]

theorem pair_local (x : X) :
    ∃ s : Finset P.Display, ∀ᶠ y in 𝓝 x, w.pair y = ∑ a ∈ s, w.term a y := by
  obtain ⟨N,hN,hf⟩ := w.lf x
  refine ⟨hf.toFinset,?_⟩
  filter_upwards [hN] with y hy
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    exact hf.mem_toFinset.mpr ⟨y,(w.mem_active _ _).mp ha,hy⟩
  · intro a _ ha
    rw [mem_active,not_not] at ha
    simp [term,ha]

theorem smooth_pair (b : P.Display) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun z ↦ w.pair (b.e.symm z) (b.basisVector (b.e.symm z) i)
      (b.basisVector (b.e.symm z) j)) b.domain := by
  intro y hy
  obtain ⟨s,hs⟩ := w.pair_local (b.e.symm y)
  apply ContDiffAt.contDiffWithinAt
  refine (ContDiffAt.sum (s := s) (fun a _ ↦ w.smooth_term a b i j hy)).congr_of_eventuallyEq ?_
  filter_upwards [b.e.continuousAt_symm hy.1 hs] with z hz
  simp only [show w.pair (b.e.symm z) = ∑ a ∈ s, w.term a (b.e.symm z) from hz,
    LinearMap.sum_apply]

end Weights

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
