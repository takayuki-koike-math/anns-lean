module

public import ANNS.ChapterIII.MarkedThresholdResolveOpen

/-! # ANNS III.2.71–72. Eliminating the last residual level while retaining the entire exceptional product -/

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

theorem Schedule.realize (hm : 0 < m) (s : Threshold.Schedule E u m k) :
    ∀ [Fintype ι] {R : LocRingSpC} {D : ι → Set R.space},
      faces D ⊆ E → ∀ h : Boundary D, Resolves h (single h u) m univ k := by
  induction s with
  | finish a =>
    intro _ R D e h
    apply Resolves.start
    rw [Threshold.empty h e a]
    exact empty_subset _
  | @step ι E u m k C c _ _ ih =>
    intro _ R D e h
    have hc := c.nonempty hm
    obtain ⟨T,π,b,h',z⟩ := h.next hc
    apply Resolves.step b (along h hc c.weight) (Compatible.stratum_step h hc b)
    rw [transform h hc b c.weight,preimage_univ]
    exact ih hm (z.subset e) h'

variable [Fintype ι]

theorem monomial (h : Boundary D) (u : ι → ℕ) (hm : 0 < m) :
    ∃ k, Resolves h (single h u) m univ k := by
  obtain ⟨k,s⟩ := Threshold.schedule (faces D) u hm
  exact ⟨k,s.realize hm (Subset.refl _) h⟩


variable {h : Boundary D} {M : FiniteIdeal R} {K : Set R.space}

theorem Resolves.mul_unit (a : Resolves h M m K k)
    (e : ∀ x ∈ K, x ∈ locus (M * A).ideal m → A.atPoint x = ⊤) :
    Resolves h (M * A) m K k := by
  obtain ⟨T,π,r,B,σ,_,F,f,p,t,w,z⟩ := a
  exact ⟨T,π,r,_,σ,_,F,f,p,t.multiply A,w,projected_unit h.manifold t e z⟩

theorem residual_zero (a : ResidualBound M m A 0)
    (e : M = single h u * A) (hm : 0 < m) :
    ∃ k, Resolves h M m univ k := by
  obtain ⟨k,f⟩ := monomial h u hm
  subst M
  exact ⟨k,f.mul_unit (fun _ _ hx => a.zero hx)⟩

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
