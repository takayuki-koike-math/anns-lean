module

public import ANNS.ChapterIII.SamuelNearEnlarge

/-! # ANNS III.2.71–72. Preservation of one bound and the log resolution on every inverse-image square -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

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

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

/-- A chosen morphism with a finite bound on the number of blowups. -/
structure LogBound (π : T ⟶ R) (d : ℕ) : Prop where
  log : LogResolution (singularIdeal R) π
  length : ∃ n ≤ d, Steps π (singular R) n

theorem LogBound.pull (a : LogBound π d)
    [LocallyRingedSpace.IsOpenImmersion i.val] {f : L ⟶ S} (D : Square i f π) :
    LogBound f d := by
  have h := a.log.proper
  rw [singular_support h.target] at h
  obtain ⟨n,b,s⟩ := a.length
  obtain ⟨m,c,t⟩ := steps_on_square D h s
  have g := log_on_square D a.log
  rw [singular_ideal_pull] at g
  rw [SingularLocus.preimage_open] at t
  exact ⟨g,m,c.trans b,t⟩

theorem LogBound.restrict (a : LogBound π d) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    ∃ (L : LocRingSpC) (f : L ⟶ S), Nonempty (Square i f π) ∧ LogBound f d := by
  obtain ⟨L,f,⟨D⟩⟩ := inverse_image i π
  exact ⟨L,f,⟨D⟩,a.pull D⟩

theorem LogBound.desingularizes (a : LogBound π d) : Desingularizes R d := by
  have h := a.log.proper.target
  obtain ⟨n,b,s⟩ := a.length
  have e := a.log.principal.normal
  rw [singular_support h] at e
  exact of_steps h a.log.proper.targetReduced a.log.smooth s b e

theorem HasLog.bound (a : HasLog R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (d : ℕ), LogBound π d := by
  obtain ⟨T,π,b⟩ := a
  obtain ⟨n,s⟩ := b.steps
  rw [singular_support b.proper.target] at s
  exact ⟨T,π,n,b,n,le_rfl,s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
