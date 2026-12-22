module

public import ANNS.ChapterIII.DepthLoci

/-! # ANNS III.2.71–72. Decrease on the intrinsic blow-up and comparison with every ambient chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth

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

variable {q : S ⟶ unionSpace D A} {k : ℕ} {f : L ⟶ S}

theorem stage_drop [Finite ι] (h : Boundary D) (hn : 2 ≤ A.card)
    (a : Stage q (atLeast (unionSpace D A) A.card)) (z : S.space) :
    count S z < A.card := by
  have ha : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T,π,d,b,_⟩ := h.next ha
  obtain ⟨u,_,t⟩ := restrict_step h (Finset.Subset.refl A) hn d
  rw [deepest h] at a
  obtain ⟨e,_,_⟩ := (universal a).unique (universal t)
  let _ := iso_open e
  rw [← count_open e.hom (complex b (carried A)) a.over.source]
  exact drops h ha d _

theorem stage_exists [Finite ι] (h : Boundary D) (hn : 2 ≤ A.card) :
    ∃ (S : LocRingSpC) (q : S ⟶ unionSpace D A),
      Stage q (atLeast (unionSpace D A) A.card) ∧ ∀ z, count S z < A.card := by
  have hz := top_smooth h hn (le_refl A.card)
  have hs := anti (unionSpace D A) hn
  rw [two_eq h] at hs
  obtain ⟨S,q,t,_⟩ := Gluing.stage (complex h A) (red h A) hz
    ((dense_outside (complex h A) (red h A)).mono (compl_subset_compl.mpr hs))
  exact ⟨S,q,t,stage_drop h hn t⟩

theorem compare (g : unionSpace D A ⟶ S)
    [LocallyRingedSpace.IsOpenImmersion g.val] (h : Boundary D)
    (a : Stage f (atLeast S A.card))
    {u : T ⟶ unionSpace D A} (t : Stage u (Separation.center D A A)) :
    Nonempty (IdentityGluing.Square g u f) := by
  apply RegularCenter.comparison (universal a) g
  rw [IdentityGluing.vanishing_pull,atLeast_open g a.over.target (complex h A),deepest h]
  exact universal t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth
