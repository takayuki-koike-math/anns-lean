module

public import ANNS.ChapterIII.SeparationMarked

/-! # ANNS III.2.71–72. The exceptional mark and the singular locus under the intrinsic blow-up -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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

variable {q : unionSpace (upstairs π D C) (carried A) ⟶ unionSpace D A}

theorem marked_eq (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card)
    (eq : q ≫ embed D A = embed (upstairs π D C) (carried A) ≫ π) :
    q.val.base ⁻¹' marked D A = marked (upstairs π D C) (carried A) := by
  unfold marked
  rw [← marks_eq h hc hn π]
  ext z
  have he : (embed D A).val.base (q.val.base z) =
      π.val.base ((embed (upstairs π D C) (carried A)).val.base z) := map_comp _ _ eq z
  simp only [mem_preimage,he]

theorem singular_sub (h : Boundary D) (h' : Boundary (upstairs π D C))
    (eq : q ≫ embed D A = embed (upstairs π D C) (carried A) ≫ π) :
    singular (unionSpace (upstairs π D C) (carried A)) ⊆ q.val.base ⁻¹' singular (unionSpace D A) := by
  rw [singular_eq h',singular_eq h]
  intro z hz
  have he : (embed D A).val.base (q.val.base z) =
      π.val.base ((embed (upstairs π D C) (carried A)).val.base z) := map_comp _ _ eq z
  simp only [mem_preimage,he]
  exact seam_over h A C π hz

theorem transform [Finite ι] (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (q : unionSpace (upstairs π D C) (carried A) ⟶ unionSpace D A),
      Stage π (stratum D C) ∧ Boundary (upstairs π D C) ∧
      Refines (faces D) C (faces (upstairs π D C)) ∧
      q ≫ embed D A = embed (upstairs π D C) (carried A) ≫ π ∧ Stage q (center D A C) ∧
      q.val.base ⁻¹' marked D A = marked (upstairs π D C) (carried A) ∧
      singular (unionSpace (upstairs π D C) (carried A)) ⊆
        q.val.base ⁻¹' singular (unionSpace D A) := by
  obtain ⟨T,π,d,k,t⟩ := h.next (C := C) (Finset.card_pos.mp (by omega))
  obtain ⟨q,e,s⟩ := restrict_step h hc hn d
  exact ⟨T,π,q,d,k,t,e,s,marked_eq h hc hn e,singular_sub h k e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
