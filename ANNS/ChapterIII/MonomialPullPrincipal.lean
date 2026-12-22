module

public import ANNS.ChapterIII.MonomialPullSupport

/-! # ANNS III.2.71–72. A minimum term generates the whole stalk including its multiplicities -/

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

theorem Boundary.term_principal (h : Boundary D) (p : R.space) (u : ι → ℕ) :
    (term D p u).IsPrincipal := by
  have hs (i : ι) : ∃ s, branch D p i = Ideal.span {s} := by
    have ht := invertible_hypersurface (R := R) (A := D i)
      ⟨h.manifold,h.analytic i,(h.one i).2⟩
    obtain ⟨s,_,he⟩ := (invertible_iff_local.mp ht).germs p
    exact ⟨s,he⟩
  choose s he using hs
  have he' (i : ι) : branch D p i ^ u i = Ideal.span {s i ^ u i} := by
    rw [he,Ideal.span_singleton_pow]
  unfold term
  simp only [he']
  rw [Ideal.prod_span_singleton]
  exact ⟨⟨_,rfl⟩⟩

theorem Boundary.anti (h : Boundary D) {v : ι → ℕ} (hl : LeOn u v (through D x)) :
    term D x v ≤ term D x u := by
  apply Finset.prod_le_prod
  intro i _
  by_cases hi : x ∈ D i
  · exact Ideal.pow_le_pow_right (hl _ hi)
  rw [h.unit_iff.mpr hi,Ideal.top_pow,Ideal.top_pow]

theorem Presented.least (e : Presented I D w) (h : Boundary D)
    {t : σ} (hm : ∀ a, LeOn (w t) (w a) (through D x)) :
    I.atPoint x = term D x (w t) := by
  rw [e]
  exact le_antisymm (iSup_le fun a => h.anti (hm a)) (le_iSup (fun a => term D x (w a)) t)

theorem Presented.principal (e : Presented I D w) (h : Boundary D)
    (hm : Principal (faces D) w) (p : R.space) : (I.atPoint p).IsPrincipal := by
  obtain ⟨t,ht⟩ := hm _ ⟨p,rfl⟩
  rw [e.least h ht]
  exact h.term_principal p (w t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
