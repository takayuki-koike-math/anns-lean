module

public import ANNS.ChapterIII.MarkedThresholdClearsWith

/-! # ANNS III.2.71–72. Realizing the finite strategy by smooth analytic blowups in arbitrary dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}

theorem Schedule.execute (hm : 0 < m) (s : Threshold.Schedule E u m k) :
    ∀ [Fintype ι] {R : LocRingSpC} {D : ι → Set R.space},
      faces D ⊆ E → ∀ h : Boundary D, ClearsWith h (single h u) m univ k := by
  induction s with
  | finish a =>
    intro _ R D e h
    apply ClearsWith.start
    rw [Threshold.empty h e a]
    exact empty_subset _
  | @step ι E u m k C c _ _ ih =>
    intro _ R D e h
    have hc := c.nonempty hm
    obtain ⟨T,π,b,h',z⟩ := h.next hc
    apply ClearsWith.step b (along h hc c.weight) (Preserves.stratum_step h hc b)
    rw [transform h hc b c.weight,preimage_univ]
    exact ih hm (z.subset e) h'

variable [Fintype ι]

theorem resolve (h : Boundary D) (u : ι → ℕ) (hm : 0 < m) :
    ∃ k, ClearsWith h (single h u) m univ k := by
  obtain ⟨k,s⟩ := Threshold.schedule (faces D) u hm
  exact ⟨k,s.execute hm (Subset.refl _) h⟩

theorem resolve_uniform (u : ι → ℕ) (hm : 0 < m) :
    ∃ k, ∀ {R : LocRingSpC} {D : ι → Set R.space} (h : Boundary D),
      ClearsWith h (single h u) m univ k := by
  obtain ⟨k,s⟩ := Threshold.schedule univ u hm
  exact ⟨k,fun h => s.execute hm (subset_univ _) h⟩

theorem resolve_presented (h : Boundary D) (e : ∀ x, A.atPoint x = term D x u) (hm : 0 < m) :
    ∃ k, ClearsWith h A m univ k := by
  have eq := FiniteIdeal.ext (A := A) (B := single h u)
    (fun x => (e x).trans (stalk h u x).symm)
  rw [eq]
  exact resolve h u hm

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
