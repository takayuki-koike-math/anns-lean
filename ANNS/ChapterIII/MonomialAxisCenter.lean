module

public import ANNS.ChapterIII.MonomialAxisPerturb

/-! # ANNS III.2.71–72. Each nonempty set of labels gives an admissible smooth geometric center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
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

theorem Boundary.dense (b : Boundary D) (hc : C.Nonempty) :
    Dense (stratum D C)ᶜ := by
  obtain ⟨i,hi⟩ := hc
  intro x
  by_cases hx : x ∈ stratum D C
  · obtain ⟨a⟩ := b.charts x
    rw [mem_closure_iff]
    intro W ho hw
    obtain ⟨q,hq,he⟩ := (dense_plane_compl a.dom (a.slot ⟨i,hx _ hi⟩)).inter_open_nonempty
      _ (ho.preimage a.map.val.base.hom.continuous)
      ⟨a.p,show a.map.val.base a.p ∈ W by rwa [a.here]⟩
    exact ⟨_,hq,fun h => he ((a.on (hx _ hi) q).mp (h i hi))⟩
  exact subset_closure (show x ∈ (stratum D C)ᶜ from hx)

theorem Boundary.regular (b : Boundary D) (hc : C.Nonempty) :
    Smooth R (stratum D C) ∧ PureCodim R (stratum D C) C.card := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Finset.card_pos.mpr hc))
  have h (p : R.space) (hp : p ∈ stratum D C) :
      (∃ m, SmoothLocus.At R (stratum D C) p m) ∧
      Codimension.atPoint R (stratum D C) p = C.card := by
    obtain ⟨m,⟨a⟩⟩ := b.align hp hn
    obtain ⟨ht,hd⟩ := smooth_from_form a.chart
    exact ⟨⟨m,ht⟩,hd.trans hn.symm⟩
  exact ⟨⟨b.intersection C,fun p hp => (h p hp).1⟩,fun p hp => (h p hp).2⟩

theorem Boundary.one (b : Boundary D) (i : ι) :
    Smooth R (D i) ∧ PureCodim R (D i) 1 := by
  have he : stratum D {i} = D i := by ext; simp [stratum]
  simpa only [he,Finset.card_singleton] using b.regular (Finset.singleton_nonempty i)

theorem Boundary.blow (b : Boundary D) (hc : C.Nonempty) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π (stratum D C) ∧ BlowsUp (vanishing R (stratum D C)) π ∧
      IsComplexManifold T ∧ Smooth T (π.val.base ⁻¹' stratum D C) ∧
      Simple T (π.val.base ⁻¹' stratum D C) :=
  step b.manifold (b.regular hc).1 (b.dense hc)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
