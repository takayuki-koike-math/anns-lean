module

public import ANNS.ChapterIII.SeparationCenter

/-! # ANNS III.2.71–72. The transformed union is the universal blow-up of its intrinsic center -/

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

def oldIndex (ι : Type) : ι ↪ Option ι := ⟨some,fun _ _ h => Option.some.inj h⟩

def carried (A : Finset ι) : Finset (Option ι) := A.map (oldIndex ι)

theorem mem_carried {l : Option ι} :
    l ∈ carried A ↔ ∃ i ∈ A, some i = l := Finset.mem_map

theorem some_carried : some i ∈ carried A ↔ i ∈ A := by
  simp [mem_carried]

theorem none_carried : none ∉ carried A := by simp [mem_carried]

theorem strict_eq (π : T ⟶ R) (D : ι → Set R.space) (A C : Finset ι) :
    strict π (stratum D C) (selected D A) = selected (upstairs π D C) (carried A) := by
  rw [strict_selected]
  ext z
  constructor
  · rintro ⟨l,hl,hz⟩
    exact ⟨some l,some_carried.mpr hl,hz⟩
  rintro ⟨l,hl,hz⟩
  obtain ⟨i,hi,rfl⟩ := mem_carried.mp hl
  exact ⟨i,hi,hz⟩

theorem restrict_step (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card)
    (d : Stage π (stratum D C)) :
    ∃ q : unionSpace (upstairs π D C) (carried A) ⟶ unionSpace D A,
      q ≫ embed D A = embed (upstairs π D C) (carried A) ≫ π ∧ Stage q (center D A C) := by
  have ha := StrictBlowup.restrict_center d.over (universal d)
    (defining D A).presentation (embed_range h A) (complex h A) (red h A)
    (h.hypersurface A).2.1 ((stratum_seam hc hn).trans seam_subset) (center_dense h hc hn)
  rw [strict_eq] at ha
  obtain ⟨q,e,v,t⟩ := ha
  exact ⟨q,e,.universal v (center_smooth h hc hn) t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
