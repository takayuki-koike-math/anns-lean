module

public import ANNS.ChapterIII.MonomialAxisCriterion

/-! # ANNS III.2.71–72. An open coordinate chart pulled back along an open immersion, with ordered indices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

theorem overlap_chart (f : model Ω ⟶ R) (j : T ⟶ R)
    [hf : LocallyRingedSpace.IsOpenImmersion f.val]
    [hj : LocallyRingedSpace.IsOpenImmersion j.val]
    (hy : f.val.base p = j.val.base y) (e : Fin m ≃ Fin m) :
    ∃ (B : Opens (H m)) (g : model B ⟶ T) (k : model B ⟶ model Ω) (q : B),
      LocallyRingedSpace.IsOpenImmersion g.val ∧ g.val.base q = y ∧
      g ≫ j = k ≫ f ∧ k.val.base q = p ∧
      ∀ (z : B) i, (show Ω from k.val.base z).val i = z.val (e i) := by
  let W : Set Ω := f.val.base ⁻¹' range j.val.base
  have ho : IsOpen W := hj.base_open.isOpen_range.preimage f.val.base.hom.continuous
  let B : Opens (H m) := ⟨shift e.symm 0 ⁻¹' (Subtype.val '' W),
    (Ω.isOpen.isOpenMap_subtypeVal W ho).preimage (shift_continuous e.symm 0)⟩
  have h (z : B) : shift e.symm 0 z.val ∈ Ω := by
    obtain ⟨w,_,hw⟩ := z.property
    rw [← hw]
    exact w.property
  let k := chartMap e.symm 0 h
  let _ := chartMap_open e.symm 0 h
  let _ : LocallyRingedSpace.IsOpenImmersion (k ≫ f).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (k.val ≫ f.val))
  have hi : range (k ≫ f).val.base ⊆ range j.val.base := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨w,hw,hz⟩ := (show B from z).property
    have he : k.val.base z = w := Subtype.ext ((chartMap_base e.symm 0 h z).trans hz.symm)
    change k.val.base z ∈ W
    rwa [he]
  obtain ⟨g,hg,hc⟩ := sub_open (k ≫ f) j hi
  let q : B := ⟨unshift e.symm 0 p.val,p,⟨y,hy.symm⟩,(shift_unshift e.symm 0 p.val).symm⟩
  have hp : k.val.base q = p :=
    Subtype.ext ((chartMap_base e.symm 0 h q).trans (shift_unshift e.symm 0 p.val))
  refine ⟨B,g,k,q,hg,?_,hc,hp,?_⟩
  · apply hj.base_open.injective
    exact (map_comp _ _ hc q).trans ((congrArg f.val.base hp).trans hy)
  intro z i
  unfold k
  rw [chartMap_base]
  simp [shift]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
