module

public import ANNS.ChapterIII.KazamaTwoSections
public import ANNS.ChapterIII.KazamaCohomologyZero

/-! # ANNS III.2.199. Homeomorphisms on the two terms of the section complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 895000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

section Compare
variable {E D : Type} [AddCommGroup E] [AddCommGroup D] [Module ℂ E] [Module ℂ D]
  [TopologicalSpace E] [TopologicalSpace D]

def byTesting (e : E ≃ₗ[ℂ] D)
    (test : ∀ {T : Type} [TopologicalSpace T] (f : T → E),
      Continuous f ↔ Continuous (fun x => e (f x))) : E ≃L[ℂ] D :=
  { e with
    continuous_toFun := (test id).mp continuous_id
    continuous_invFun := (test e.symm).mpr
      (continuous_id.congr fun x => (e.apply_symm_apply x).symm) }

end Compare

def readCellTop (U : Opens ℂ) (p : 0 < r) (j : R ≤ ‖a‖*r) :
    let _ := sectionTop A hu (region A hu (cell U p j))
    O A hu (region A hu (cell U p j)) ≃L[ℂ] Band U r R := by
  let _ := sectionTop A hu (region A hu (cell U p j))
  exact byTesting (readCell A hu U p j) (fun f => sections_cont_single A hu p j f)

def piecesTop (U : Opens ℂ) :
    let _ := sectionTop A hu (firstRegion A hu U)
    let _ := sectionTop A hu (secondRegion A hu U)
    (O A hu (firstRegion A hu U) × O A hu (secondRegion A hu U)) ≃L[ℂ] E0 A U := by
  let _ := sectionTop A hu (firstRegion A hu U)
  let _ := sectionTop A hu (secondRegion A hu U)
  let _ := sectionTop A hu (region A hu (cell U A.pos A.width.le))
  let _ := sectionTop A hu (region A hu (cell U A.mpos (top_bound A)))
  exact (readCellTop A hu U A.pos A.width.le).prodCongr (readCellTop A hu U A.mpos (top_bound A))

theorem piecesTop_apply (f : chartPair A hu U) :
    let _ := sectionTop A hu (firstRegion A hu U)
    let _ := sectionTop A hu (secondRegion A hu U)
    piecesTop A hu U f = pieces A hu U f := rfl

include c in
theorem cover_overlap : ∀ z ∈ intersection A hu U,
    z ∈ π A hu '' patch U A.m A.M ∨ z ∈ π A hu '' patch U A.l A.h := by
  rw [intersection_eq A hu c]
  rintro _ ⟨x,hx|hx,rfl⟩
  · exact Or.inl ⟨x,hx,rfl⟩
  exact Or.inr ⟨x,hx,rfl⟩

def overlapTop :
    let _ := sectionTop A hu (intersection A hu U)
    O A hu (intersection A hu U) ≃L[ℂ] E1 A U := by
  let _ := sectionTop A hu (intersection A hu U)
  exact byTesting (overlapIso A hu c) (fun f =>
    sections_cont_pair A hu A.mpos A.pos (mid_maps A hu U) (seam_maps A hu c)
      (cover_overlap A hu c) f)

theorem overlapTop_apply (s : O A hu (intersection A hu U)) :
    let _ := sectionTop A hu (intersection A hu U)
    overlapTop A hu c s = overlaps A hu c s := rfl

end ANNS.ChapterIII.Kazama.Suspension

