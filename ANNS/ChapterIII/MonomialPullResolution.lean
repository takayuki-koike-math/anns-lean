module

public import ANNS.ChapterIII.MonomialPullRestriction

/-! # ANNS III.2.71–72. Global log resolution for monomial ideals in arbitrary dimension -/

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

attribute [local instance] Panel.immersion
variable {W : Set R.space} (c : Panel π y a)

open Along
variable {i j : Fin m} {A B : Set R.space}

variable {i₀ : ι} {u : ι → ℕ} {w : σ → ι → ℕ}

variable [Fintype ι]

variable [Finite σ] [Nonempty σ]

theorem Presented.resolve (e : Presented I D w) (h : Boundary D)
    (hf : LocallyFinitelyGenerated I.asModule) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  obtain ⟨_,s⟩ := finite_schedule (faces D) w
  obtain ⟨T,π,_,d⟩ := s.execute subset_rfl h e hf
  exact ⟨T,π,d⟩

/-- A single length works simultaneously for all open restrictions.
Steps with empty center are allowed by the definition of Steps. -/
theorem Presented.uniform (e : Presented I D w) (h : Boundary D)
    (hf : LocallyFinitelyGenerated I.asModule) :
    ∃ n, Schedule (faces D) w n ∧
      ∀ {L : LocRingSpC} (f : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val],
        ∃ (T : LocRingSpC) (π : T ⟶ L),
          Steps π (extendIdeal f I).support n ∧ LogResolution (extendIdeal f I) π := by
  obtain ⟨n,s⟩ := finite_schedule (faces D) w
  exact ⟨n,s,fun f _ => s.execute (faces_inverse f D) (h.restrict f)
    (e.restrict f) (extend_finite f hf)⟩

/-- III.2.71 and (168) for a fixed finite system of monomial exponents
along a labelled SNC family, without compactness or purity of dimension. -/
theorem monomial_2_71 (h : Boundary D) (hf : LocallyFinitelyGenerated I.asModule)
    (e : Presented I D w) (K : Set R.space) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := by
  obtain ⟨_,_,r⟩ := e.uniform h hf
  obtain ⟨T,π,_,a⟩ := r (inclusion R ⊤)
  exact ⟨⊤,subset_univ _,T,π,a,a.formula_168⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
