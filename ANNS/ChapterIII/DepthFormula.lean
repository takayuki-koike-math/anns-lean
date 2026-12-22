module

public import ANNS.ChapterIII.DepthLabels

/-! # ANNS III.2.71–72. Counting through the labelled presentation and open subcharts -/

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

theorem ambient_count (h : Boundary D) (A : Finset ι) (x : R.space) :
    (branches R x (setGerm R x (selected D A))).ncard = (here D A x).card := by
  rw [← ncard_coe_finset]
  symm
  refine ncard_congr (fun i _ => setGerm R x (D i)) (fun i hi => label_component h hi) ?_ ?_
  · intro i j hi hj e
    exact by_contra fun hn => incomparable h (mem_here.mp hi).2 (mem_here.mp hj).2 hn e.le
  intro P hp
  obtain ⟨i,⟨hi,he⟩,_⟩ := component_label h hp
  exact ⟨i,hi,he⟩

theorem formula (h : Boundary D) (p : (unionSpace D A).space) :
    count (unionSpace D A) p = (here D A ((embed D A).val.base p)).card :=
  (count_vanishing h.space (h.hypersurface A).2.1 p).trans (ambient_count h A _)

theorem embedded (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (h : Boundary D)
    (he : range c.val.base = selected D A) (y : T.space) :
    count T y = (here D A (c.val.base y)).card := by
  obtain ⟨e,eq,_⟩ := equiv_union k hr hc h he
  let _ := iso_open e
  have hb : (embed D A).val.base (e.hom.val.base y) = c.val.base y :=
    congrArg (fun u : T ⟶ R => u.val.base y) eq
  rw [← count_open e.hom (complex h A) k y,formula h,hb]

theorem count_le (h : Boundary D) (p : (unionSpace D A).space) :
    count (unionSpace D A) p ≤ A.card := by
  rw [formula h]
  exact Finset.card_le_card (here_subset _ _ _)

theorem here_eq :
    here D A x = A ↔ x ∈ stratum D A :=
  ⟨fun e _ hi => (mem_here.mp (e.ge hi)).2,fun hz =>
    Finset.Subset.antisymm (here_subset _ _ _) fun _ hi => mem_here.mpr ⟨hi,hz _ hi⟩⟩

theorem deepest (h : Boundary D) (A : Finset ι) :
    atLeast (unionSpace D A) A.card = Separation.center D A A := by
  ext p
  change A.card ≤ count (unionSpace D A) p ↔ (embed D A).val.base p ∈ stratum D A
  rw [formula h,← here_eq]
  exact ⟨fun hl => Finset.eq_of_subset_of_card_le (here_subset _ _ _) hl,
    fun he => by rw [he]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth
