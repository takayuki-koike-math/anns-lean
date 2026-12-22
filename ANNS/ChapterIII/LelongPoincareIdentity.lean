module

public import ANNS.ChapterIII.ChartCurrentMatching

/-! # ANNS III.2.99. Formula (173) on every chart including the singular zeros -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation

variable {h a C K} {q : R.space} {f : Sections R.space ⊤}

open Bidegree.MeasureCoefficients Hypersurface
variable {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

open OneOne
open scoped TensorProduct
variable {Ω : Opens (H n)}

def ddc (T : Bidegree.Current Ω) : CoeffCurrent Ω :=
  Bidegree.d (Bidegree.currentDirection Ω)
    (Bidegree.dc (Bidegree.currentDirection Ω) (T ⊗ₜ[ℂ] 1))

theorem ddc_type (T : Bidegree.Current Ω) :
    ddc T ∈ Bidegree.forms (Bidegree.Current Ω) n 1 1 := by
  rw [ddc,ddc_current]
  exact Submodule.smul_mem _ _ (Bidegree.matrixCurrent_type _ _)

theorem ddc_identity (T : Bidegree.Current Ω) :
    ddc T = (Complex.I / (2 * (Real.pi:ℂ))) •
      Bidegree.onCurrents Ω .hol (Bidegree.onCurrents Ω .anti (T ⊗ₜ[ℂ] 1)) :=
  Bidegree.ddc_currents _

theorem ddc_matches (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀) (q : R.space) :
    Matches h a C K T₀ q (ddc (logDistribution h a q f)) := by
  refine ⟨ddc_type _,fun β φ g hg ↦ ?_⟩
  obtain ⟨b⟩ := projection_exists β
  rw [ddc,ddc_current,rowAction_smul,rowAction_matrix β b,projection_log hf ht β φ hg]
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

/-- Formula (173) for the coefficient current of the divisor. No resolution input. -/
theorem formula_173 (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀)
    {S : CoeffCurrent (domain h a q)} (hs : Matches h a C K T₀ q S) :
    let U := domain h a q
    let L := logDistribution h a q f
    ddc L = S ∧ (Complex.I / (2 * (Real.pi:ℂ))) •
      Bidegree.onCurrents U .hol (Bidegree.onCurrents U .anti (L ⊗ₜ[ℂ] 1)) = S := by
  have he := (ddc_matches hf ht q).unique hs
  exact ⟨he,(ddc_identity _).symm.trans he⟩

theorem unique_coefficients (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀) (q : R.space) :
    ∃! S,Matches h a C K T₀ q S :=
  ⟨_,ddc_matches hf ht q,fun _ hs ↦ hs.unique (ddc_matches hf ht q)⟩

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
