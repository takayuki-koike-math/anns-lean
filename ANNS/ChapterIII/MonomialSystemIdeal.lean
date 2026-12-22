module

public import ANNS.ChapterIII.MonomialSystemEquations

/-! # ANNS III.2.71–72. Construction and uniqueness of the monomial ideal sheaf -/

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

variable {K : Set R.space}

def ideal (D : ι → Set R.space) (w : σ → ι → ℕ) : DefiningIdeal R :=
  conditions fun p => ⨆ t, term D p (w t)

theorem Equations.product_mem (a : Equations D U) (w : σ → ι → ℕ) (t : σ) :
    a.product (w t) ∈ (ideal D w).onOpen U := by
  intro p hp
  have he := a.germ (w t) ⟨p,hp⟩
  apply (le_iSup (fun l => term D p (w l)) t)
  rw [he]
  exact Ideal.subset_span (mem_singleton _)

theorem Boundary.presentation (h : Boundary D) (w : σ → ι → ℕ) :
    Presented (ideal D w) D w := by
  intro p
  refine le_antisymm (condition_le _ p) (iSup_le fun t => ?_)
  obtain ⟨U,hp,⟨a⟩⟩ := h.equations p
  rw [a.germ (w t) ⟨p,hp⟩]
  exact (Ideal.span_singleton_le_iff_mem _).mpr ((ideal D w).germ_mem hp (a.product_mem w t))

theorem Presented.unique (h : Boundary D) :
    Presented I D w ↔ I = ideal D w := by
  refine ⟨fun e => ?_,fun e => e.symm ▸ h.presentation w⟩
  apply DefiningIdeal.ext_stalk
  intro p
  exact (e p).trans (h.presentation w p).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
