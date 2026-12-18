module

public import ANNS.ChapterIII.LiftSectionFunctions

/-! # ANNS III.2.89. The Appendix proof on an arbitrary complex space, with no use of the disk criterion. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

open Plurisubharmonic.Poles Oka.Grauert

variable {ι : Type} [Fintype ι]

def logSections (R : LocRingSpC) (s : ι → Sections R.space ⊤) (x : R.space) : WithBot ℝ :=
  potential (fun i ↦ atPointValue R x (s i))

theorem logSections_pole {s : ι → Sections R.space ⊤} :
    logSections R s x = ⊥ ↔ ∀ i,atPointValue R x (s i) = 0 :=
  pole

theorem logSections_eval {s : ι → Sections R.space ⊤}
    (hx : ∃ i, atPointValue R x (s i) ≠ 0) :
    logSections R s x = (Real.log (∑ i, ‖atPointValue R x (s i)‖ ^ 2) : WithBot ℝ) := by
  have hh : sumSq (fun i ↦ atPointValue R x (s i)) ≠ 0 := fun e ↦
    let ⟨i,hi⟩ := hx
    hi (sumSq_zero.mp e i)
  exact ite_eq_right hh

theorem log_sections_on [Nonempty ι] (h : IsComplexSpace R)
    (s : ι → Sections R.space U) {v : ι → R.space → ℂ}
    (hv : ∀ i,∀ p : U,R.value p (s i) = v i p) :
    PshOn (base h) (fun y ↦ potential (fun i ↦ v i y)) U := by
  intro p hp
  let a := (patch_exists h p).some
  obtain ⟨S,F,ho,hm,ha,he⟩ := lift_family a hp s hv
  exact ⟨a,S,_,ho,hm,log_sum_psh ho F ha,
    he.mono fun _ hy ↦ congrArg potential (funext hy)⟩

theorem mini_exercise_2_89 [Nonempty ι] (h : IsComplexSpace R) (s : ι → Sections R.space ⊤) :
    PshOn (base h) (logSections R s) univ :=
  log_sections_on (U := ⊤) h s (v := fun i y ↦ atPointValue R y (s i)) fun _ _ ↦ rfl

theorem logSections_zero_locus [Nonempty ι] (h : IsComplexSpace R)
    (s : ι → Sections R.space ⊤) :
    PshOn (base h) (logSections R s) univ ∧
    {x | logSections R s x = ⊥} = {x | ∀ i,atPointValue R x (s i) = 0} :=
  ⟨mini_exercise_2_89 h s,Set.ext fun _ ↦ logSections_pole⟩

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
