module

public import ANNS.ChapterIII.OpenMapLift

/-! # ANNS III.2.71–72. Mapping a quotient model to a coordinate domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L B C : LocRingSpC} {α : Type}
open Modification IdentityGluing Cartier Cartier.Pullback
open QuotientCoherence (germAt germAt_res)
attribute [local instance] OpenLift.incl_open
variable {U : Opens R.space} {V : Opens T.space} {x : T.space}

open LocalCoordinates LocalComparison Atlas ANNS.ChapterIII.ComplexTangent
variable {n m : ℕ} {Ω : Opens (H n)} {Δ : Opens (H m)}

theorem tuple_pull (i : S ⟶ R) (s : Fin m → Sections R.space ⊤) (p : S.space) :
    tuple (R := S) (fun k => pull i (s k)) p = tuple (R := R) s (i.val.base p) :=
  funext fun k => value_pull i p (s k)

theorem quotient_map (J : DefiningIdeal (model Ω)) (s : Fin m → Sections J.object.space ⊤)
    (p : J.base) (hp : tuple (R := J.object) s p ∈ Δ) :
    ∃ V : Opens (model Ω).space, p.val ∈ V ∧
      ∃ f : source J V ⟶ model Δ, ∀ k, pull f (coord Δ k) = pull (incl J V) (s k) := by
  obtain ⟨U,hu,a,ha⟩ := J.lift_global s p
  let x : U := ⟨p.val,hu⟩
  have h : (fun k => (model Ω).value (U := U) x (a k)) ∈ Δ := by
    have e : (fun k => (model Ω).value (U := U) x (a k)) = tuple (R := J.object) s p :=
      funext fun k => value_lift J (a k) (s k) (ha k) ⟨p,hu⟩
    rwa [e]
  obtain ⟨V,j,hv,w⟩ := shrink a (domain Ω).modeled x h
  let F := toModel ((domain Ω).modeled.restrict V) (onWindow a j) w
  refine ⟨V,hv,inside J V ≫ F,?_⟩
  intro k
  rw [pull_comp,show pull F (coord Δ k) = _ from toModel_pull _ _ _ k]
  exact along_window J j (a k) (s k) (ha k)

theorem local_tuple (h : IsComplexSpace R) (s : Fin m → Sections R.space ⊤)
    (p : R.space) (hp : tuple (R := R) s p ∈ Δ) :
    ∃ (S : LocRingSpC) (i : S ⟶ R) (v : S ⟶ model Δ),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ p ∈ range i.val.base ∧
      ∀ k, pull v (coord Δ k) = pull i (s k) := by
  obtain ⟨U,hu,n,Ω,J,_,⟨e⟩⟩ := h.chart p
  let i := e.inv ≫ inclusion R U
  have := iso_open e.symm
  have hi : LocallyRingedSpace.IsOpenImmersion i.val := comp_open e.symm.hom (inclusion R U)
  let z : J.base := e.hom.val.base (⟨p,hu⟩ : (R.restrict U).space)
  have hz : i.val.base z = p :=
    congrArg (fun v : R.restrict U ⟶ R => v.val.base ⟨p,hu⟩)
      (e.hom_inv_id_assoc (inclusion R U))
  obtain ⟨V,hv,v,he⟩ := quotient_map (Δ := Δ) J (fun k => pull i (s k)) z
    (by rw [tuple_pull,hz]; exact hp)
  have : LocallyRingedSpace.IsOpenImmersion (incl J V).val := OpenLift.incl_open _ _
  refine ⟨_,incl J V ≫ i,v,comp_open _ _,⟨⟨z,hv⟩,hz⟩,?_⟩
  intro k
  rw [pull_comp]
  exact he k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
