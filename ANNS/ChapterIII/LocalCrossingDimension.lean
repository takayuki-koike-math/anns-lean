module

public import ANNS.ChapterIII.LocalCrossingResolution

/-! # ANNS III.2.71–72. The number of local branches is bounded by the local dimension plus one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

open Dimension
open scoped ENat

theorem dimension_union (h : Boundary D) (p : (unionSpace D A).space) :
    ambient (unionSpace D A) p + 1 = ambient R ((embed D A).val.base p) := by
  let x := (embed D A).val.base p
  have ht := h.hypersurface A
  have he : localDim (unionSpace D A) p = ofGerm R x (setGerm R x (selected D A)) :=
    closed_germ (selected D A) p
  have hd : ambient (unionSpace D A) p = inside R (selected D A) x :=
    congrArg natDim he
  have hi := inside_le h.space ht.2.1 (member h p)
  have hc := ht.2.2 x (member h p)
  change ambient (unionSpace D A) p + 1 = ambient R x
  change inside R (selected D A) x ≤ ambient R x at hi
  unfold Codimension.atPoint at hc
  omega

theorem here_dimension (h : Boundary D) (A : Finset ι) (x : R.space) :
    (here D A x).card ≤ ambient R x := by
  by_cases ht : (here D A x).Nonempty
  · have he : x ∈ stratum D (here D A x) := fun _ hi => (mem_here.mp hi).2
    rw [← (h.regular ht).2 x he]
    exact Nat.sub_le _ _
  rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.card_empty]
  exact Nat.zero_le _

theorem count_dimension (h : Boundary D) (p : (unionSpace D A).space) :
    Depth.count (unionSpace D A) p ≤ ambient (unionSpace D A) p + 1 := by
  rw [formula h,dimension_union h]
  exact here_dimension h A _

theorem Charts.local_bound (g : Charts E) (h : IsComplexSpace R) (x : R.space) :
    Depth.count R x ≤ ambient R x + 1 := by
  obtain ⟨a,p,rfl⟩ := g x
  rw [count_open a.enter h a.space,ambient,Dimension.open_eq]
  exact count_dimension a.good p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
