module

public import ANNS.ChapterIII.ResolutionOpenCrossings

/-! # ANNS III.2.71–72. Log resolution and its length on a prescribed inverse image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem steps_on_square (D : Square i ρ π) (a : Over π W) (s : Steps π W n) :
    ∃ m ≤ n, Steps ρ (i.val.base ⁻¹' W) m := by
  obtain ⟨L,φ,m,hm,t,⟨E⟩⟩ := restrict_steps s i
  obtain ⟨e,_,he⟩ := compare_square D E
  have b := modification D a
  have c := modification E a
  have k := iso_over b.source c.source b.sourceReduced c.sourceReduced e
  exact ⟨m,hm,by rw [← he]; exact t.comp (.iso k)⟩

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem pull_principal (D : Square i ρ π) (a : Principalized I π) :
    Principalized (extendIdeal i I) ρ := by
  constructor
  · rw [← D.ideal]
    exact invertible_pull D.lift a.invertible
  rw [extend_support]
  exact simple_square D a.normal

theorem log_on_square (D : Square i ρ π) (a : LogResolution I π) :
    LogResolution (extendIdeal i I) ρ := by
  obtain ⟨n,s⟩ := a.steps
  obtain ⟨m,_,t⟩ := steps_on_square D a.proper s
  refine ⟨manifold D.lift a.smooth,⟨m,?_⟩,?_,pull_principal D a.principal⟩
  · rwa [extend_support]
  rw [extend_support]
  exact modification D a.proper

theorem log (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (a : LogResolution I π) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T),
      LogResolution (extendIdeal i I) ρ ∧ Nonempty (Square i ρ π) := by
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i π
  exact ⟨S,ρ,log_on_square D a,⟨D⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
