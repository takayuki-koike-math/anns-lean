module

public import ANNS.ChapterIII.PositiveTail
public import ANNS.ChapterIII.SiuAnalyticInputs

/-! # ANNS III.2.103. Induction from a one-prime removal to simultaneous finite subtraction -/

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

theorem SingleRemoval.up_to (hr : SingleRemoval h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hi : IsIntegral h a C K P.val (n-1) V₀) (hle : c ≤ divisorial h S P) :
    Positive h a C K (U₀ - (c : ℂ) • V₀) := by
  have ht := hr U₀ S hu hs P V₀ hi
  have hp := ht.add ((positive_integral hn hi).scale (sub_nonneg.mpr hle))
  rw [Complex.ofReal_sub,sub_smul (divisorial h S P : ℂ) (c:ℂ) V₀,sub_add_sub_cancel] at hp
  exact hp

theorem sub_insert (U₀ : Current h a C K) (F : Family h a C K ((n-1)*2))
    (w : Component R → ℝ) {J : Finset (Component R)} (hp : P ∉ J) :
    U₀ - partialSum F w (insert P J) =
      U₀ - partialSum F w J - (w P : ℂ) • F.term P := by
  rw [partialSum,Finset.sum_insert hp,add_comm,← sub_sub]
  rfl

theorem finite_removal (hl : LocalPotentials h a C K) (hr : SingleRemoval h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hf : Terms h a C K F) (hw : ∀ P,w P ≤ divisorial h S P) (J : Finset (Component R)) :
    Positive h a C K (U₀ - partialSum F w J) ∧
      ∃ S',Represents h a C K (U₀ - partialSum F w J) S' ∧
        ∀ Q ∉ J,divisorial h S Q = divisorial h S' Q := by
  induction J using Finset.induction_on with
  | empty =>
    rw [partialSum,Finset.sum_empty,sub_zero]
    exact ⟨hu,S,hs,fun _ _ ↦ rfl⟩
  | @insert P J hp ih =>
    obtain ⟨ht,Z,hz,he⟩ := ih
    have hp' := hr.up_to (P := P) hn ht hz (hf P) ((hw P).trans_eq (he P hp))
    obtain ⟨Y,hy⟩ := hl _ hp'
    rw [sub_insert U₀ F w hp]
    refine ⟨hp',Y,hy,?_⟩
    intro Q hq
    simp only [Finset.mem_insert,not_or] at hq
    exact (he Q hq.2).trans (hz.off_prime F (P := P) hy hn hq.1)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
