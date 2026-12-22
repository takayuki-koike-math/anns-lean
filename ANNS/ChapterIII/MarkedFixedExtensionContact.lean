module

public import ANNS.ChapterIII.MarkedFixedExtensionInduction

/-! # ANNS III.2.71–72. Resolving with invariant global maximal contact and an arbitrary invariant boundary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {Y₀ : Set R.space}
variable {Φ : InvariantCondition}

def FixedContact : InvariantCondition := fun R Γ Z A n =>
  ∃ (m : ℕ) (M : FiniteIdeal R) (g : IsComplexManifold R), n = m+1 ∧
    Contact g A m M ∧ Γ.Keeps M ∧ FixedLabel Γ M.ideal.support Z

namespace FixedContact

theorem empty (c : Contact g A n M) (a : Γ.Keeps M) : FixedContact R Γ ∅ A (n+1) := by
  refine ⟨n,M,g,rfl,c,a,Empty,inferInstance,_,c.toSimpleEquation.as_boundary g,
    a.support,fun i => i.elim,?_⟩
  ext x
  simp [selected]

theorem stable : Stable FixedContact := by
  constructor
  · rintro R T Γ Z A n ⟨m,M,g,rfl,c,l,h⟩ v _ _ i hi
    have u := h.pull v i
    rw [← M.support_pull] at u
    exact ⟨m,M.pull i,_,rfl,c.restrict i,l.pull v (.chart i),u⟩
  rintro R T Γ Z W A n π ⟨m,M,g,rfl,c,l,h⟩ e _ _ b a w p
  have v := CoefficientTransform.start c
  exact ⟨m,_,_,rfl,(v.up b a).contact,l.up e g b p (v.along_contact a),
    h.up c.toSimpleEquation l e b p (v.along_contact a) w⟩

theorem solve (u : EquivariantMaximal d) : SolvesFixed FixedContact ↑(d+1) 0 := by
  apply SolvesFixed.zero
  rintro R Γ Y K A n _ e a ⟨m,M,g,rfl,c,l,ι,t,D,z,_,q,rfl⟩ hd hc _
  exact (c.invariant_step z u hd hc e l a q).mono Subset.rfl subset_union_right

end FixedContact

theorem Contact.invariant_boundary (c : Contact g A n M) (u : EquivariantMaximal d)
    (z : FixedBoundary Γ Z) (e : Γ.Generated) (p : Γ.Keeps A) (t : Γ.Keeps M)
    (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    EquivariantResolution Γ Z A (n+1) K :=
  SolvesFixed.boundary FixedContact.stable (FixedContact.solve u) u z e p
    (FixedContact.empty c t) hd hc (Nat.succ_pos _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
