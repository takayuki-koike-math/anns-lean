module

public import ANNS.ChapterIII.RationalLelongLevels
public import ANNS.ChapterIII.DivisorialSeries
public import ANNS.ChapterIII.WeakLimitCurrent

/-! # ANNS III.2.103. Finite positivity bounds imply absolute summability on every smooth test -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}

theorem Below.absolute (hb : Below F w U₀) (hw : ∀ P,0 ≤ w P) (hf : Terms h a C K F)
    (f : FormTest h a C K) :
    Summable fun P ↦ ‖term F w P f‖ := by
  obtain ⟨g,hg,he⟩ := uniform_majorant h a C K f
  refine summable_of_sum_le (c := (U₀ g).re) (fun _ ↦ norm_nonneg _) ?_
  intro J
  have hp := (Complex.le_def.mp ((hb J).positive g hg)).1
  rw [sub_apply,Complex.sub_re,Complex.zero_re,partial_apply,Complex.re_sum] at hp
  refine le_trans (Finset.sum_le_sum fun P _ ↦ ?_) (sub_nonneg.mp hp)
  rw [term_apply,term_apply,norm_mul,Complex.norm_of_nonneg (hw P),Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (he _ _ (hf P)) (hw P)

theorem weak_of_countable (hc : (Function.support w).Countable)
    (hs : ∀ f : FormTest h a C K,Summable fun P ↦ term F w P f) :
    ∃! V₀,WeakSum F w V₀ := by
  let I := Function.support w
  let _ : Countable I := countable_coe_iff.mpr hc
  let H : Finset I → Current h a C K := fun J ↦ ∑ P ∈ J,term F w P.val
  let S := fun f ↦ ∑' P,term F w P f
  have he (f : FormTest h a C K) : Tendsto (fun J ↦ H J f) atTop (𝓝 (S f)) := by
    have hi : Function.support (fun P ↦ term F w P f) ⊆ I := by
      intro P hp hz
      exact hp (by change term F w P f = 0; rw [term_apply,show w P = 0 from hz,Complex.ofReal_zero,zero_mul])
    have hh := (hasSum_subtype_iff_of_support_subset hi).mpr (hs f).hasSum
    simp only [H,sum_apply]
    exact hh
  obtain ⟨V,hv⟩ := weak_limit h a C K H S he
  have ht : WeakSum F w V := by
    intro f
    rw [hv]
    exact (hs f).hasSum
  exact ⟨V,ht,fun _ hu ↦ WeakSum.unique hu ht⟩

theorem Below.converges (hb : Below F w U₀) (hw : ∀ P,0 ≤ w P)
    (hc : (Function.support w).Countable) (hf : Terms h a C K F) :
    ∃! V₀,WeakSum F w V₀ :=
  weak_of_countable hc (fun f ↦ (hb.absolute hw hf f).of_norm)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
