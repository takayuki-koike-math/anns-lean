module

public import ANNS.ChapterIII.SeparationBound

/-! # ANNS III.2.71–72. Testing an open coordinate chart against reduced complex spaces -/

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

theorem reduced_model_ext (h : IsComplexSpace R) (hr : Reduced R) {f g : R ⟶ model Ω}
    (e : ∀ p, f.val.base p = g.val.base p) : f = g := by
  apply morphism_ext f g h.noetherian
  intro i
  apply ReducedFunctions.ext h hr
  intro p
  exact (base_coord f p.val i).symm.trans
    ((congrArg (fun q : Ω => q.val i) (e p.val)).trans (base_coord g p.val i))

theorem model_ext {f g : model Δ ⟶ model Ω} (e : ∀ p, f.val.base p = g.val.base p) :
    f = g :=
  reduced_model_ext (example_2_31_i (example_2_3_domain Δ))
    (Components.manifold_reduced (example_2_3_domain Δ)) e

theorem window (h : IsComplexSpace R) (hr : Reduced R)
    (V : Opens R.space) (f : model Ω ⟶ R)
    (hi : ∀ p, f.val.base p ∈ V) (hj : Function.Injective f.val.base)
    (hu : ∀ {S : LocRingSpC}, IsComplexSpace S → Reduced S → ∀ g : S ⟶ R,
      (∀ p, g.val.base p ∈ V) → ∃ u : S ⟶ model Ω, u ≫ f = g) :
    LocallyRingedSpace.IsOpenImmersion f.val := by
  let j := inclusion R V
  have he : range f.val.base ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact range_subset_iff.mpr hi
  let b := OpenLift.factor j f he
  have hb : b ≫ j = f := OpenLift.factor_comp j f he
  obtain ⟨q,hq⟩ := hu (space_out j h) (ReducedFunctions.reduced_open j hr)
    j (fun p => p.property)
  have h₁ : b ≫ q = 𝟙 (model Ω) := by
    apply model_ext
    intro p
    apply hj
    have ht : (b ≫ q) ≫ f = 𝟙 _ ≫ f := by rw [Category.assoc,hq,hb,Category.id_comp]
    exact map_comp _ _ ht p
  have h₂ : q ≫ b = 𝟙 _ := by
    let _ := OpenLift.mono j
    apply (cancel_mono j).mp
    rw [Category.assoc,hb,hq,Category.id_comp]
  let e : model Ω ≅ R.restrict V := ⟨b,q,h₁,h₂⟩
  let _ := iso_open e
  rw [← hb]
  exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (e.hom.val ≫ j.val))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
