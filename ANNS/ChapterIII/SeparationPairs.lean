module

public import ANNS.ChapterIII.SeparationTransform

/-! # ANNS III.2.71–72. A finite measure decreases by at least two at every separation -/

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

variable {E : Faces ι} {F : Faces (Option ι)}

def pending (E : Faces ι) (A : Finset ι) : Set (ι × ι) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ Meet E p.1 p.2}

theorem pending_symm (hp : (i,j) ∈ pending E A) : (j,i) ∈ pending E A :=
  ⟨hp.2.1,hp.1,Ne.symm hp.2.2.1,hp.2.2.2.symm⟩

theorem none_pending (he : pending (faces D) A = ∅) : seam D A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨i,hi,j,hj,hij,h₁,h₂⟩
  exact (eq_empty_iff_forall_notMem.mp he (i,j))
    ⟨hi,hj,hij,through D x,⟨x,rfl⟩,h₁,h₂⟩

theorem pair_choice (he : seam D A ≠ ∅) :
    ∃ i j, (i,j) ∈ pending (faces D) A := by
  obtain ⟨⟨i,j⟩,hp⟩ := ne_empty_iff_nonempty.mp (mt none_pending he)
  exact ⟨i,j,hp⟩

theorem pending_sub (t : Refines E C F) :
    pending F (carried A) ⊆ Prod.map some some '' pending E A := by
  rintro ⟨a,b⟩ ⟨ha,hb,hd,hm⟩
  obtain ⟨i,hi,ei⟩ := mem_carried.mp ha
  obtain ⟨j,hj,ej⟩ := mem_carried.mp hb
  change some i = a at ei
  change some j = b at ej
  subst a b
  exact ⟨(i,j),⟨hi,hj,fun e => hd (congrArg some e),t.old hm⟩,rfl⟩

theorem decrease [Finite ι] (hp : (i,j) ∈ pending E A) (t : Refines E {i,j} F) :
    (pending F (carried A)).ncard + 2 ≤ (pending E A).ncard := by
  have hi : (some i,some j) ∉ pending F (carried A) := fun e => t.separate e.2.2.2
  have hj : (some j,some i) ∉ pending F (carried A) := fun e => hi (pending_symm e)
  have he : (some i,some j) ∉ insert (some j,some i) (pending F (carried A)) := by
    simp [hi,show i ≠ j from hp.2.2.1]
  have hs : insert (some i,some j) (insert (some j,some i) (pending F (carried A))) ⊆
      Prod.map some some '' pending E A :=
    insert_subset ⟨(i,j),hp,rfl⟩
      (insert_subset ⟨(j,i),pending_symm hp,rfl⟩ (pending_sub t))
  have hn := (ncard_le_ncard hs).trans (ncard_image_le (s := pending E A))
  rw [ncard_insert_of_notMem he,ncard_insert_of_notMem hj] at hn
  exact hn

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
