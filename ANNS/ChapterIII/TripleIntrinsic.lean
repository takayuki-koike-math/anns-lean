module

public import ANNS.ChapterIII.TripleSpace

/-! # ANNS III.2.92. Both signs on the reduced space, with no real derivative in any local presentation. -/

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

open Plurisubharmonic.TriplePoint

namespace Triple

open ReducedFunctions Resolution.GradientBridge

theorem psh_both : PshOn (base space) (Plane.ofReal valueFn) univ ∧
    PshOn (base space) (Plane.ofReal (-valueFn)) univ := by
  obtain ⟨F,G,_,_,hp,hq,he⟩ := ambient_signs
  have e := same_reduced space isReduced
  constructor
  · exact e.iff_on.mpr (of_global (P := ps) (g := Plane.ofReal F) presentation hp
      (fun x ↦ congrArg (fun r : ℝ ↦ (r : WithBot ℝ)) (he _ (equation x)).1.symm))
  exact e.iff_on.mpr (of_global (P := ps) (g := Plane.ofReal G) presentation hq
    (fun x ↦ congrArg (fun r : ℝ ↦ (r : WithBot ℝ)) (he _ (equation x)).2.symm))

def standardPatch : Space.Patch (base space) origin :=
  (same_reduced space isReduced).symm.patch (globalPatch presentation origin)

theorem obstruction {f : H 2 → ℝ} (hf : DifferentiableAt ℝ f 0)
    (he : valueFn =ᶠ[𝓝 origin] f ∘ coordinates J) : False := by
  apply no_derivative hf
  filter_upwards [standardPatch.neighborhood he] with z hz
  intro h
  obtain ⟨p,rfl⟩ := range_j.ge (show z ∈ {z | poly z = 0} from h)
  exact hz p trivial rfl

theorem any_embedding (a : Space.Patch (base space) origin) (f : H a.dim → ℝ)
    (hf : DifferentiableAt ℝ f (a.j origin)) :
    ¬ (valueFn =ᶠ[𝓝 origin] f ∘ a.j) := by
  intro he
  obtain ⟨G,hg,he'⟩ := standardPatch.change a
  have ha : DifferentiableAt ℝ f (G (standardPatch.j origin)) :=
    (show a.j origin = G (standardPatch.j origin) from he'.eq_of_nhds) ▸ hf
  exact obstruction (ha.comp _ (hg.differentiableAt.restrictScalars ℝ))
    (he.trans (he'.fun_comp f))

theorem no_C1 : ¬ CkAt (base space) 1 valueFn origin := by
  rintro ⟨a,S,f,ho,hx,hf,he⟩
  have h : ContDiffOn ℝ 1 f S := hf
  exact any_embedding a f ((h.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero) he

end Triple

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
