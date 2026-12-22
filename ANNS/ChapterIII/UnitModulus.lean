module

public import ANNS.ChapterIII.CircleToPicard

/-! # ANNS III.2.130. The norm and phase of local holomorphic units in a unitary flat gauge -/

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

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

def extension (R : LocRingSpC) {U : Opens R.space} (s : UnitSec R U) (p : R.space) :=
  if h : p ∈ U then valAt R s ⟨p,h⟩ else 0

theorem extension_val (s : UnitSec R U) (p : U) : extension R s p.val = valAt R s p :=
  dite_eq_left p.property

theorem unit_log (a : IsComplexSpace R) (s : UnitSec R U) :
    PshOn (base a) (logNorm ∘ extension R s) U :=
  logNorm_psh (s := (toUnit R s).val) a fun p ↦ (extension_val s p).symm

theorem unit_phase_local [CompactSpace R.space] (a : IsComplexSpace R)
    (s : UnitSec R U) {v : R.space → WithBot ℝ} (hv : PshOn (base a) v univ)
    (he : ∀ p : U, v p = logNorm (valAt R s p)) :
    IsLocallyConstant (valAt R s) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro z
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hm : ∀ᶠ y in 𝓝 p.val, ‖extension R s y‖ = ‖extension R s p.val‖ := by
    filter_upwards [compact_peak hv p.val,U.isOpen.mem_nhds p.property] with y hy hu
    rw [extension_val s ⟨y,hu⟩,extension_val s p,← logNorm_eq,← he,← he]
    exact hy
  have hl := modulus_peak (s := (toUnit R s).val) a
    (v := extension R s) (fun q ↦ (extension_val s q).symm) p.property hm
  filter_upwards [(continuous_subtypeVal.continuousAt (x := p)).eventually hl] with y hy
  change valAt R s y = z
  rw [← extension_val,hy,extension_val]
  exact hp

def normalize (z : ℂ) (hz : z ≠ 0) : Additive Circle :=
  Additive.ofMul ⟨z / (‖z‖:ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

def normalized (R : LocRingSpC) {U : Opens R.space} (s : UnitSec R U)
    (h : IsLocallyConstant (valAt R s)) : Phase R U :=
  ⟨fun p ↦ normalize (valAt R s p) (valAt_ne s p),by
    let f := fun z : ℂ ↦ if hz : z ≠ 0 then normalize z hz else 0
    have he : (fun p ↦ normalize (valAt R s p) (valAt_ne s p)) = f ∘ valAt R s := by
      ext1 p
      simp [f,valAt_ne]
    rw [he]
    exact h.comp f⟩

theorem normalized_value (s : UnitSec R U) (h : IsLocallyConstant (valAt R s)) (p : U) :
    phase R (normalized R s h) p = valAt R s p / (‖valAt R s p‖:ℂ) := rfl

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
