module

public import ANNS.ChapterIII.SamuelNearBound

/-! # ANNS III.2.71–72. Uniform simultaneous log resolution with a bound over a compact set of singular points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1440000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

theorem contains_of_singular (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : i.val.base '' singular S ⊆ K) :
    range i.val.base ⊆ K ∪ (singular R)ᶜ := by
  rintro _ ⟨x,rfl⟩
  by_cases b : i.val.base x ∈ singular R
  · exact Or.inl (a ⟨x,(SingularLocus.preimage_open i).le b,rfl⟩)
  exact Or.inr b

/-- One resolution, one length bound, and simultaneous restriction to all open
immersions whose singular points map into the prescribed compact set. -/
theorem uniform_log (h : IsComplexSpace R) (hr : Reduced R) (k : IsCompact K) :
    ∃ U : Opens R.space, K ∪ (singular R)ᶜ ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (d : ℕ), LogBound π d ∧
        ∀ {S : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
          i.val.base '' singular S ⊆ K →
          ∃ (v : S ⟶ R.restrict U) (L : LocRingSpC) (f : L ⟶ S),
            LocallyRingedSpace.IsOpenImmersion v.val ∧ v ≫ inclusion R U = i ∧
              Nonempty (Square v f π) ∧ LogBound f d := by
  have m : (K ∪ (singular R)ᶜ) ∩ singular R ⊆ K := by
    rintro x ⟨l,b⟩
    exact l.resolve_right (not_not.mpr b)
  obtain ⟨U,c,a⟩ := ((log_near h hr k).enlarge h hr m).ordinary
  obtain ⟨T,π,d,b⟩ := a.bound
  refine ⟨U,c,T,π,d,b,?_⟩
  intro S i hi w
  obtain ⟨v,hv,e⟩ := sub_open i (inclusion R U)
    ((contains_of_singular i w).trans (c.trans (OpenLift.incl_range R U).ge))
  obtain ⟨L,f,z,t⟩ := b.restrict v
  exact ⟨v,L,f,hv,e,z,t⟩

theorem uniform_length (h : IsComplexSpace R) (hr : Reduced R) (k : IsCompact K) :
    ∃ d : ℕ, ∀ {S : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
      i.val.base '' singular S ⊆ K → Desingularizes S d := by
  obtain ⟨U,_,T,π,d,_,u⟩ := uniform_log h hr k
  refine ⟨d,?_⟩
  intro S i hi w
  obtain ⟨_,_,_,_,_,_,a⟩ := u i w
  exact a.desingularizes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
