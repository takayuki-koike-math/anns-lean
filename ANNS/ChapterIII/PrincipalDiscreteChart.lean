module

public import ANNS.ChapterIII.PrincipalPointManifold
public import ANNS.ChapterIII.DomainInclusion

/-! # ANNS III.2.71–72. Restricting a crossing chart without changing its coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

theorem sub_model {D : Opens (H n)} (U : Set D) (hu : IsOpen U) :
    ∃ (V : Opens (H n)) (j : model V ⟶ model D),
      LocallyRingedSpace.IsOpenImmersion j.val ∧ range j.val.base = U ∧
      ∀ q : V, (j.val.base q).val = q.val := by
  let V : Opens (H n) := ⟨Subtype.val '' U,D.isOpen.isOpenMap_subtypeVal _ hu⟩
  have h : range (Euclidean.incl V).val.base ⊆ range (Euclidean.incl D).val.base := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,_,e⟩ := p.property
    exact ⟨q,e⟩
  obtain ⟨j,hj,hc⟩ := sub_open _ _ h
  have e (q : V) : (j.val.base q).val = q.val := map_comp _ _ hc q
  refine ⟨V,j,hj,?_,e⟩
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨z,hz,f⟩ := q.property
    exact (show z = j.val.base q from Subtype.ext (f.trans (e q).symm)) ▸ hz
  intro hp
  exact ⟨⟨p.val,p,hp,rfl⟩,Subtype.ext (e _)⟩

theorem normal_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : T.space} (a : NormalAt R W (i.val.base y)) : NormalAt T (i.val.base ⁻¹' W) y := by
  obtain ⟨c,s,hs,ha⟩ := a
  let U : Set c.V := c.i.val.base ⁻¹' range i.val.base
  have hu : IsOpen U := (embedding i).isOpen_range.preimage (embedding c.i).continuous
  obtain ⟨V,j,hj,hv,e⟩ := sub_model U hu
  obtain ⟨p,hp⟩ := hv.ge (show c.center ∈ U from ⟨y,c.atCenter.symm⟩)
  have h : range (j ≫ c.i).val.base ⊆ range i.val.base := by
    rintro _ ⟨q,rfl⟩
    exact hv.le ⟨q,rfl⟩
  have := comp_open j c.i
  obtain ⟨k,hk,he⟩ := sub_open _ _ h
  have eq (q : V) : i.val.base (k.val.base q) = c.i.val.base (j.val.base q) :=
    map_comp _ _ he q
  have hkp : k.val.base p = y := by
    apply (embedding i).injective
    rw [eq,hp,c.atCenter]
  refine ⟨⟨c.dim,V,k,hk,p,hkp⟩,s,hs,?_⟩
  have ht : Tendsto j.val.base (𝓝 p) (𝓝 c.center) := by
    rw [← hp]
    exact (embedding j).continuous.continuousAt
  change ∀ᶠ q in 𝓝 p, i.val.base (k.val.base q) ∈ W ↔ ∃ z ∈ s, q.val z = p.val z
  filter_upwards [ht.eventually ha] with q hq
  rw [eq,hq,e,← hp,e]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
