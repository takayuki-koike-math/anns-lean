module

public import ANNS.ChapterIII.StrictSubspacePoint

/-! # ANNS III.2.71–72. Reduction to point blow-ups of domains in complex coordinate space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}
variable {c : S ⟶ R} {b : L ⟶ T} {q : L ⟶ S}

theorem point_from_domains
    (a : ∀ (n : ℕ) (D : Opens (H (n+1))) (p : D), HasPoint (model D) p)
    (h : IsComplexSpace R) (hr : Reduced R) (hd : Dense ({x} : Set R.space)ᶜ) :
    HasPoint R x := by
  obtain ⟨U,hx,n,V,J,hJ,⟨e⟩⟩ := h.chart x
  let i := e.inv ≫ inclusion R U
  have := iso_open e.symm
  have : LocallyRingedSpace.IsOpenImmersion i.val := comp_open e.symm.hom (inclusion R U)
  let y : J.object.space := e.hom.val.base (⟨x,hx⟩ : (R.restrict U).space)
  have hy : i.val.base y = x :=
    congrArg (fun v : R.restrict U ⟶ R => v.val.base ⟨x,hx⟩)
      (e.hom_inv_id_assoc (inclusion R U))
  have hg := dense_open i hd
  have hy' : i.val.base ⁻¹' {x} = ({y} : Set J.object.space) :=
    (congrArg (fun p => i.val.base ⁻¹' {p}) hy.symm).trans (fiber_eq i (embedding i).injective y)
  rw [preimage_compl,hy'] at hg
  rw [← hy]
  refine HasPoint.extend i h hr (HasPoint.closed J.presentation
    (space_out i h) (ReducedFunctions.reduced_open i hr) ?_ hg ?_)
  · rw [J.inclusion_range]
    exact analytic_support J hJ.1
  cases n with
  | zero =>
    let : Nonempty J.object.space.toPresheafedSpace := ⟨y⟩
    obtain ⟨z,hz⟩ := hg.nonempty
    have e' : J.inclusionMap.val.base z = J.inclusionMap.val.base y :=
      Subtype.ext (funext fun i => Fin.elim0 i)
    exact (hz (J.inclusion_closed.injective e')).elim
  | succ n => exact a n V _

theorem point_at_singular
    (a : ∀ (n : ℕ) (D : Opens (H (n+1))) (p : D), HasPoint (model D) p)
    (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ Reduction.singular R) :
    HasPoint R x :=
  point_from_domains a h hr
    ((dense_outside h hr).mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
