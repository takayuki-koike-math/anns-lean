module

public import ANNS.ChapterIII.SeparationProjection

/-! # ANNS III.2.71–72. An adapted chart restricts to a chart of the reduced closed space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

variable {O : Opens (H (m+r))} {c : T ⟶ R} {u : model O ⟶ R}

/-- A chart cutting out the image set-theoretically suffices on a
reduced closed subspace, also in codimension greater than one. -/
theorem slice_open (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hu : LocallyRingedSpace.IsOpenImmersion u.val)
    (e : ∀ z : O, u.val.base z ∈ range c.val.base ↔ Slice.last m r z.val = 0)
    (f : model (cut O) ⟶ T) (hf : f ≫ c = insertZero O ≫ u) :
    LocallyRingedSpace.IsOpenImmersion f.val := by
  let V : Opens T.space := ⟨c.val.base ⁻¹' range u.val.base,
    hu.base_open.isOpen_range.preimage c.val.base.hom.continuous⟩
  have hb (p : cut O) : c.val.base (f.val.base p) = u.val.base ((insertZero O).val.base p) :=
    map_comp _ _ hf p
  apply window h hr V f (fun p => ⟨_,(hb p).symm⟩)
  · intro p q hq
    exact insert_injective O (hu.base_open.injective
      ((hb p).symm.trans ((congrArg c.val.base hq).trans (hb q))))
  intro L hl rl g hg
  have he : range (g ≫ c).val.base ⊆ range u.val.base := range_subset_iff.mpr hg
  let k := OpenLift.factor u (g ≫ c) he
  have hk : k ≫ u = g ≫ c := OpenLift.factor_comp u (g ≫ c) he
  obtain ⟨b,eb⟩ := project_slice O hl rl k
    (fun p => (e _).mp ⟨g.val.base p,(map_comp _ _ hk p).symm⟩)
  let _ := hc.mono
  exact ⟨b,(cancel_mono c).mp (by rw [Category.assoc,hf,← Category.assoc,eb,hk])⟩

theorem slice_chart (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hu : LocallyRingedSpace.IsOpenImmersion u.val)
    (e : ∀ z : O, u.val.base z ∈ range c.val.base ↔ Slice.last m r z.val = 0) :
    ∃ f : model (cut O) ⟶ T, LocallyRingedSpace.IsOpenImmersion f.val ∧
      f ≫ c = insertZero O ≫ u := by
  have hs : range (insertZero O ≫ u).val.base ⊆ range c.val.base := by
    apply range_subset_iff.mpr
    intro p
    exact (e _).mpr (insert_last O p)
  obtain ⟨f,hf,_⟩ := StrictBlowup.through hc rfl
    (example_2_31_i (example_2_3_domain (cut O)))
    (Components.manifold_reduced (example_2_3_domain (cut O))) _ hs
  exact ⟨f,slice_open h hr hc hu e f hf,hf⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
