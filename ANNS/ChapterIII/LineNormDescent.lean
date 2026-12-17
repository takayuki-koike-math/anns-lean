module

public import ANNS.ChapterIII.LineNormChoice

/-! # ANNS III.2.23. Smoothness in every chart and every frame, and uniqueness -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

variable {ι : Type}

namespace NormData

variable (d : NormData L ι)

theorem smooth_value {z : H a.dim} (hz : z ∈ a.domain) (i : ι)
    (hi : a.e.symm z ∈ (d.chart i).base) :
    ContDiffAt ℝ ∞ (d.value i ∘ a.e.symm) z := by
  let b := d.chart i
  have ht : ContDiffAt ℝ ∞ (a.coords b) z :=
    (a.analytic hz (good_chart b.admitted (b.source hi))).contDiffAt.restrict_scalars ℝ
  have hs : ContDiffAt ℝ ∞ (d.value i ∘ b.e.symm) (a.coords b z) :=
    (d.smooth i).contDiffAt (b.domain.isOpen.mem_nhds (b.to_domain hi))
  apply (hs.comp z ht).congr_of_eventuallyEq
  filter_upwards [(a.e.continuousAt_symm hz.1).eventually (b.base.isOpen.eventually_mem hi)]
    with y hy
  exact congrArg (d.value i) (b.e.left_inv (b.source hy)).symm

theorem smooth_pair (j k : Fin 1) :
    ContDiffOn ℝ ∞ (fun z ↦ d.globalPair (a.e.symm z)
      (a.basisVector (a.e.symm z) j) (a.basisVector (a.e.symm z) k)) a.domain := by
  rw [Subsingleton.elim j 0,Subsingleton.elim k 0]
  intro z hz
  obtain ⟨i,hi⟩ := d.cover (a.e.symm z)
  let b := d.chart i
  have hc : ContDiffAt ℝ ∞ (b.coefficient a 0 0 ∘ a.e.symm) z :=
    (a.analytic hz (b.coefficient_good a 0 0 hi (a.from_domain hz))).contDiffAt.restrict_scalars ℝ
  have hs := (hc.norm_sq ℂ).mul (d.smooth_value a hz i hi)
  apply ContDiffAt.contDiffWithinAt
  apply (Complex.ofRealCLM.contDiff.contDiffAt.comp z hs).congr_of_eventuallyEq
  filter_upwards [(a.e.continuousAt_symm hz.1).eventually (b.base.isOpen.eventually_mem hi)]
    with y hy
  exact d.global_frame a i hy

def metric : L.Metric where
  form := d.globalPair
  symm := d.global_symm
  pos := d.global_pos
  smooth := fun b ↦ d.smooth_pair b

theorem length (i : ι) (hi : x ∈ (d.chart i).base) :
    d.metric.lengthSq (d.chart i) x = d.value i x :=
  congrArg Complex.re (d.global_basis i hi)

theorem unique (h : L.Metric) (hh : ∀ i x, x ∈ (d.chart i).base →
    h.lengthSq (d.chart i) x = d.value i x) : h = d.metric := by
  have e : h.form = d.globalPair := by
    funext x
    obtain ⟨i,hi⟩ := d.cover x
    ext u v : 2
    rw [h.pair_line _ hi,hh i _ hi,d.global_eq i hi,d.pair_eq]
  cases h
  cases e
  rfl

end NormData

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
