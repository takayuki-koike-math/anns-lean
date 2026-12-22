module

public import ANNS.ChapterIII.ResolutionOpenModification

/-! # ANNS III.2.71–72. Base change of the universal property of a blow-up -/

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

theorem universal (D : Square i ρ π) (a : BlowsUp I π) (f : L ⟶ T)
    (h : IsComplexSpace L) (hf : Modules.Invertible (extendIdeal f (extendIdeal i I)).asModule) :
    ∃! u : L ⟶ S, u ≫ ρ = f := by
  obtain ⟨v,hv,he⟩ := a.universal (f ≫ i) h (by rwa [extend_comp])
  obtain ⟨u,hu⟩ := D.factor v (by
    rw [hv]
    rintro _ ⟨x,rfl⟩
    exact ⟨f.val.base x,rfl⟩)
  refine ⟨u,?_,?_⟩
  · have := OpenLift.mono i
    apply (cancel_mono i).mp
    rw [Category.assoc,← D.comm,← Category.assoc,hu,hv]
  intro w hw
  have := OpenLift.mono D.lift
  apply (cancel_mono D.lift).mp
  rw [hu]
  apply he
  rw [Category.assoc,D.comm,← Category.assoc,hw]

theorem blows_up (D : Square i ρ π) (a : BlowsUp I π) :
    BlowsUp (extendIdeal i I) ρ := by
  refine ⟨space_out D.lift a.source,space_out i a.target,?_,fun f h hf => universal D a f h hf⟩
  rw [← D.ideal]
  exact invertible_pull D.lift a.invertible

theorem universal_stage (D : Square i ρ π) (a : Over π W)
    (s : Smooth R W) (d : BlowsUp (vanishing R W) π) :
    Stage ρ (i.val.base ⁻¹' W) := by
  apply Stage.universal (modification D a) (smooth (b := i) s)
  rw [← vanishing_pull]
  exact blows_up D d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
