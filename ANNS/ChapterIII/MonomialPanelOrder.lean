module

public import ANNS.ChapterIII.MonomialPanelOverlap

/-! # ANNS III.2.71–72. Restoring the old coordinate order after taking ratios -/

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

def putLast (i : Fin (n+1)) : Fin (n+1) ≃ Fin (n+1) :=
  (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' i).symm

theorem putLast_last (i : Fin (n+1)) : putLast i (Fin.last n) = i := by
  apply (finSuccEquiv' i).injective
  simp [putLast]

theorem putLast_ratios (i : Fin (n+1)) (j : Fin n) :
    putLast i j.castSucc = i.succAbove j := by
  apply (finSuccEquiv' i).injective
  rw [putLast,Equiv.trans_apply,Equiv.apply_symm_apply,← Fin.succAbove_last_apply j,
    finSuccEquiv'_succAbove,finSuccEquiv'_succAbove]

def order (m : ℕ) (i : Fin (n+1)) : Fin (m+(n+1)) ≃ Fin (m+(n+1)) :=
  finSumFinEquiv.symm.trans
    (((Equiv.refl (Fin m)).sumCongr (putLast i)).trans finSumFinEquiv)

theorem order_left (i : Fin (n+1)) (j : Fin m) :
    order m i (j.castAdd (n+1)) = j.castAdd (n+1) := by
  simp [order]

theorem order_right (m : ℕ) (i j : Fin (n+1)) :
    order m i (Fin.natAdd m j) = Fin.natAdd m (putLast i j) := by
  simp [order]

theorem order_lead (m : ℕ) (i : Fin (n+1)) :
    order m i (Fin.natAdd m (Fin.last n)) = Fin.natAdd m i := by
  rw [order_right,putLast_last]

theorem order_ratio (m : ℕ) (i : Fin (n+1)) (j : Fin n) :
    order m i (Fin.natAdd m j.castSucc) = Fin.natAdd m (i.succAbove j) := by
  rw [order_right,putLast_ratios]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
