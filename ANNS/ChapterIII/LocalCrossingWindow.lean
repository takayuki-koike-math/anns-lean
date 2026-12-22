module

public import ANNS.ChapterIII.DepthBlowup

/-! # ANNS III.2.71–72. Open subspaces of reduced spaces by the reduced mapping property -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

theorem subspace_window (h : IsComplexSpace R) (hr : Reduced R)
    (V : Opens R.space) (f : T ⟶ R) [Mono f]
    (hi : ∀ p, f.val.base p ∈ V)
    (hu : ∀ {S : LocRingSpC}, IsComplexSpace S → Reduced S → ∀ g : S ⟶ R,
      (∀ p, g.val.base p ∈ V) → ∃ u : S ⟶ T, u ≫ f = g) :
    LocallyRingedSpace.IsOpenImmersion f.val ∧ range f.val.base = (V : Set R.space) := by
  let j := inclusion R V
  have he : range f.val.base ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact range_subset_iff.mpr hi
  let b := OpenLift.factor j f he
  have hb : b ≫ j = f := OpenLift.factor_comp j f he
  obtain ⟨q,hq⟩ := hu (space_out j h) (ReducedFunctions.reduced_open j hr)
    j (fun p => p.property)
  have h₁ : b ≫ q = 𝟙 T := by
    apply (cancel_mono f).mp
    rw [Category.assoc,hq,hb,Category.id_comp]
  have h₂ : q ≫ b = 𝟙 _ := by
    let _ := OpenLift.mono j
    apply (cancel_mono j).mp
    rw [Category.assoc,hb,hq,Category.id_comp]
  let e : T ≅ R.restrict V := ⟨b,q,h₁,h₂⟩
  let _ := iso_open e
  constructor
  · rw [← hb]
    exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (e.hom.val ≫ j.val))
  refine Subset.antisymm (range_subset_iff.mpr hi) ?_
  intro z hz
  let p : (R.restrict V).space := ⟨z,hz⟩
  exact ⟨q.val.base p,congrArg (fun u : R.restrict V ⟶ R => u.val.base p) hq⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
