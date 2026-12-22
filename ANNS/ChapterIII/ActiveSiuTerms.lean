module

public import ANNS.ChapterIII.ExactWeightSplit

/-! # ANNS III.2.103. Only active primes matter in an asserted expansion -/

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
variable {S S' : Global h.chart.atlas} {c : ℝ}

def OnSupport (F : Family h a C K ((n-1)*2)) (w : Component R → ℝ) : Prop :=
  ∀ P,w P ≠ 0 → IsIntegral h a C K P.val (n-1) (F.term P)

theorem term_unique (hf : OnSupport F w) (hg : OnSupport G w) (P : Component R) :
    term F w P = term G w P := by
  by_cases hp : w P = 0
  · have hz : (w P : ℂ) = 0 := by rw [hp,Complex.ofReal_zero]
    exact (show (w P : ℂ) • F.term P = 0 from hz.symm ▸ zero_smul ℂ (F.term P)).trans
      (show (w P : ℂ) • G.term P = 0 from hz.symm ▸ zero_smul ℂ (G.term P)).symm
  exact congrArg (fun H : Current h a C K ↦ (w P : ℂ) • H) ((hf P hp).unique (hg P hp))

theorem WeakSum.change_family (hs : WeakSum F w U₀)
    (hf : OnSupport F w) (hg : OnSupport G w) : WeakSum G w U₀ := by
  have he := funext (term_unique hf hg)
  intro f
  simp_rw [← he]
  exact hs f

theorem formula_on_support (hs : WeakSum F w (U₀ - V₀)) (f : FormTest h a C K) :
    HasSum (fun Q : Function.support w ↦ (w Q.val : ℂ) * F.term Q.val f)
      (U₀ f - V₀ f) := by
  have hi : Function.support (fun P ↦ term F w P f) ⊆ Function.support w := by
    intro P hp hz
    apply hp
    change term F w P f = 0
    rw [term_apply,show w P = 0 from hz,Complex.ofReal_zero,zero_mul]
  exact (hasSum_subtype_iff_of_support_subset hi).mpr (hs f)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
