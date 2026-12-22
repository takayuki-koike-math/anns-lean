module

public import ANNS.ChapterIII.MonomialSystemCoherent
public import Mathlib.Order.WellFoundedSet

/-! # ANNS III.2.71–72. Finite minimal exponents for an arbitrary set of monomials -/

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

def minima (w : σ → ι → ℕ) : Set (ι → ℕ) :=
  {u | Minimal (· ∈ Set.range w) u}

theorem minima_finite (w : σ → ι → ℕ) : (minima w).Finite := by
  have h : IsAntichain (· ≤ ·) (minima w) := by
    intro u hu v hv hne he
    exact hne (le_antisymm he (hv.2 hu.1 he))
  exact h.finite_of_partiallyWellOrderedOn (isPWO_of_wellQuasiOrderedLE _)

theorem below (w : σ → ι → ℕ) (t : σ) : ∃ j : minima w, j.val ≤ w t := by
  obtain ⟨u,hu,h⟩ := (isPWO_of_wellQuasiOrderedLE (Set.range w)).exists_le_minimal
    (Set.mem_range_self t)
  exact ⟨⟨u,h⟩,hu⟩

def basisWeight (w : σ → ι → ℕ) (j : minima w) : ι → ℕ := j.val

theorem finite_basis (w : σ → ι → ℕ) : Finite (minima w) := (minima_finite w).to_subtype

theorem nonempty_basis [Nonempty σ] (w : σ → ι → ℕ) : Nonempty (minima w) :=
  ⟨(below w (Classical.arbitrary σ)).choose⟩

theorem Boundary.minimal_sum (h : Boundary D) (w : σ → ι → ℕ) (p : R.space) :
    (⨆ t, term D p (w t)) = ⨆ j, term D p (basisWeight w j) := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨j,hj⟩ := below w t
    exact (h.anti (u := basisWeight w j) (v := w t) (fun i _ => hj i)).trans
      (le_iSup (fun l => term D p (basisWeight w l)) j)
  refine iSup_le fun j => ?_
  obtain ⟨t,ht⟩ := j.property.1
  unfold basisWeight
  rw [← ht]
  exact le_iSup (fun l => term D p (w l)) t

theorem Presented.basis (e : Presented I D w) (h : Boundary D) :
    Presented I D (basisWeight w) := fun p => (e p).trans (h.minimal_sum w p)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
