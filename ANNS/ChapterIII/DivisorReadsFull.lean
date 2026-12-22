module

public import ANNS.ChapterIII.LocalizationTransition
public import ANNS.ChapterIII.DivisorSignedParts
public import ANNS.ChapterIII.LocalDivisorMatching

/-! # ANNS III.2.139, (195) and (201). From horizontal rows to arbitrary test forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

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

open Principal

variable {F : Along.Family R} {P Q : Component R}

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5700

namespace LocalFormula

variable {h a C K} {q : R.space} {Ω : Opens (H n)} {g : R.space → ℂ}

open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open Bidegree.MeasureCoefficients Hypersurface OneOne
open scoped Laplacian TensorProduct
variable {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}


open Siu.Localized
open Bidegree (action)

/-- Identification on all compactly supported test forms follows from rows
and the localization of the positive and negative integration currents. -/
theorem positive_reads (hn : 0 < n) (ht : Siu.Positive h a C K T₀)
    (i : Ω ≤ domain h a q) :
    ∃ S : CoeffCurrent Ω,ReadsCurrent h a C K T₀ q S ∧
      Bidegree.action Ω S = Siu.Localized.read h a C K q i T₀ := by
  obtain ⟨S,hs,he⟩ := read_components i hn ht
  refine ⟨S,⟨i,hs.type,?_⟩,he⟩
  intro β φ g hg
  rw [horizontal_test i β φ hg,map_smul,rowAction,rowTest_const,he]
  change ((2:ℂ)^(n-1))⁻¹ * T₀ (extend h a C K q i _ _) =
    2 * (((2:ℂ)^n)⁻¹ * T₀ (extend h a C K q i _ _))
  rw [show (2:ℂ)^n = (2:ℂ)^(n-1) * 2 from by
    rw [← pow_succ,Nat.sub_add_cancel hn]]
  field_simp

variable {D₀ : Weil.Divisor R}

theorem ReadsCurrent.full {S : CoeffCurrent Ω}
    (u : ReadsCurrent h a C K T₀ q S)
    (hn : 0 < n) (ht : IsDivisorIntegral h a C K D₀ T₀) :
    Bidegree.action Ω S = Siu.Localized.read h a C K q u.target T₀ := by
  obtain ⟨U₀,V₀,hp,hm,rfl⟩ := DivisorMetric.split_current ht
  obtain ⟨P,hP,eP⟩ := positive_reads hn
    (show Siu.Positive h a C K U₀ from ⟨hp.closed,hp.bidegree hn,
      hp.positive ((Cartier.effective_compare h _).mp (DivisorMetric.part_eff h _))⟩)
    (show Ω ≤ domain h a q from u.target)
  obtain ⟨M,hM,eM⟩ := positive_reads hn
    (show Siu.Positive h a C K V₀ from ⟨hm.closed,hm.bidegree hn,
      hm.positive ((Cartier.effective_compare h _).mp (DivisorMetric.part_eff h _))⟩)
    (show Ω ≤ domain h a q from u.target)
  have eq := u.unique (hP.sub hM)
  apply LinearMap.ext
  intro η
  conv_lhs => rw [eq,map_sub,eP,eM,LinearMap.sub_apply]
  change ((2:ℂ)^n)⁻¹ * U₀ (extend h a C K q u.target _ η) -
      ((2:ℂ)^n)⁻¹ * V₀ (extend h a C K q u.target _ η) =
    ((2:ℂ)^n)⁻¹ * ((U₀ - V₀) (extend h a C K q u.target _ η))
  rw [sub_apply,mul_sub]

end LocalFormula

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
