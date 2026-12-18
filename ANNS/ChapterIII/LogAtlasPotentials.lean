module

public import ANNS.ChapterIII.PshAtlas
public import ANNS.ChapterIII.LogSumPoles
public import ANNS.ChapterIII.PshReduction

/-! # ANNS III.2.89. The Appendix construction on open sets in any manifold atlas, including an empty list of equations. -/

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

open Plurisubharmonic.Strict AnalyticGeometry.Potentials

variable {l : ℕ∞ω}

open Plurisubharmonic.Poles

variable {ι : Type} [Fintype ι]

theorem log_sum_at (F : ι → X → ℂ) (hf : ∀ i,A.Good (F i) x) :
    A.PshAt (fun z ↦ potential (fun i ↦ F i z)) x := by
  cases isEmpty_or_nonempty ι with
  | inl ht =>
    have he : (fun z ↦ potential (fun i ↦ F i z)) = fun _ ↦ ⊥ :=
      funext fun _ ↦ pole.mpr (fun i ↦ isEmptyElim i)
    rw [he]
    exact ⟨univ,isOpen_univ,trivial,bottom _⟩
  | inr ht =>
    let a := A.chart x
    have h : ∀ i, AnalyticAt ℂ (F i ∘ a.e.symm) (a.e x) := hf
    obtain ⟨S,hs,ho,hy⟩ := _root_.mem_nhds_iff.mp
      (eventually_all.mpr fun i ↦ (h i).eventually_analyticAt)
    exact ⟨S,ho,hy,log_sum_psh ho (fun i ↦ F i ∘ a.e.symm) fun i _ hz ↦ hs hz i⟩

theorem log_sum_on (F : ι → X → ℂ) (hf : ∀ i,∀ x ∈ U,A.Good (F i) x) :
    A.PshOn (fun z ↦ potential (fun i ↦ F i z)) U :=
  fun _ hx ↦ log_sum_at F fun i ↦ hf i _ hx

end Atlas

end ANNS.ChapterIII.ComplexGeometry
