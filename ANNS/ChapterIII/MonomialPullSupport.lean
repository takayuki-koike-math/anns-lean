module

public import ANNS.ChapterIII.MonomialPullExponent

/-! # ANNS III.2.71–72. A center hits every term exactly where the whole ideal vanishes -/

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

theorem term_le {p : R.space} (hi : 0 < u i₀) : term D p u ≤ branch D p i₀ :=
  Ideal.prod_le_inf.trans ((Finset.inf_le (f := fun i => branch D p i ^ u i)
    (Finset.mem_univ i₀)).trans (Ideal.pow_le_self hi.ne'))

theorem Boundary.term_top (h : Boundary D) (z : R.space)
    (hz : ∀ i ∈ through D z, u i = 0) : term D z u = ⊤ := by
  rw [term,← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : z ∈ D i
  · rw [hz i hi,pow_zero]
  rw [h.unit_iff.mpr hi,Ideal.top_pow,Ideal.one_eq_top]

theorem Presented.support (e : Presented I D w) (h : Boundary D) (p : R.space) :
    p ∈ I.support ↔ Hit w (through D p) := by
  rw [DefiningIdeal.mem_support,e]
  constructor
  · intro hn t
    by_contra! ht
    have hu : term D p (w t) = ⊤ :=
      h.term_top _ fun i hi => Nat.eq_zero_of_le_zero (ht i hi)
    exact hn (top_unique (hu ▸ le_iSup (fun a => term D p (w a)) t))
  intro hl he
  have hv : (⨆ t, term D p (w t)) ≤ maximalIdeal (LocalRing R p) := by
    refine iSup_le fun t => ?_
    obtain ⟨i,hi,hu⟩ := hl t
    exact (term_le hu).trans (IsLocalRing.le_maximalIdeal
      (show branch D p i ≠ ⊤ from fun e' => h.unit_iff.mp e' hi))
  rw [he] at hv
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique hv)

theorem Presented.contains (e : Presented I D w) (h : Boundary D) (hc : Hit w C) :
    stratum D C ⊆ I.support := by
  intro p hp
  apply (e.support h p).mpr
  intro t
  obtain ⟨i,hi,hu⟩ := hc t
  exact ⟨i,hp i hi,hu⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
