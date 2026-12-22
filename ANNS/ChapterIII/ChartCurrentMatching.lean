module

public import ANNS.ChapterIII.ProjectionAction
public import ANNS.ChapterIII.HomogeneousCurrents

/-! # ANNS III.2.99. An intrinsic current determines at most one local exterior tensor in bidegree (1,1) -/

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

theorem rowAction_separates {S S' : CoeffCurrent Ω}
    (hs : S ∈ Bidegree.forms (Bidegree.Current Ω) n 1 1)
    (hs' : S' ∈ Bidegree.forms (Bidegree.Current Ω) n 1 1)
    (he : ∀ (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test Ω),
      rowAction β S φ = rowAction β S' φ) : S = S' := by
  have hu : oneline S = oneline S' := by
    apply projection_separates
    intro β φ
    obtain ⟨b⟩ := projection_exists β
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (factor_pos β).ne'))
    rw [← rowAction_matrix β b,← rowAction_matrix β b,oneline_recover hs,oneline_recover hs']
    exact he β φ
  exact (oneline_recover hs).symm.trans ((congrArg (Bidegree.matrixCurrent singleRow) hu).trans
    (oneline_recover hs'))

/-- In the complex exterior algebra the volume form is 2^n times real Lebesgue volume.
The test `horizontal` divides a row test by 2^(n-1). These are the actual two actions. -/
structure Matches (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)
    (T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))) (q : R.space)
    (S : CoeffCurrent (domain h a q)) : Prop where
  type : S ∈ Bidegree.forms (Bidegree.Current (domain h a q)) n 1 1
  action : ∀ (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test (domain h a q))
    (g : Test h a C K ((n-1)*2)), Horizontal h a C K q (proj β) φ g →
      T₀ g = 2 * rowAction β S φ

theorem Matches.unique {S S' : CoeffCurrent (domain h a q)}
    (hs : Matches h a C K T₀ q S) (hs' : Matches h a C K T₀ q S') : S = S' := by
  apply rowAction_separates hs.type hs'.type
  intro β φ
  obtain ⟨g,hg⟩ := horizontal_exists h a C K q (proj β) (split_proj β)
    φ φ.contDiff φ.tsupport_subset φ.hasCompactSupport
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    ((hs.action β φ g hg).symm.trans (hs'.action β φ g hg))

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
