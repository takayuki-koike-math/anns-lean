module

public import ANNS.ChapterIII.MarkedDropCommon

/-! # ANNS III.2.71–72. Pointwise order drop from the marked problem one dimension lower -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

theorem CoefficientTransform.three (c : CoefficientTransform A n M C)
    (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) : Drops A (n+1) K := by
  apply c.induction_step (d := 2) _ _ hc
  · rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
    exact CleanMaximal.marks (δ := 2) clean_two
  simpa using hd

theorem local_dim_open (h : IsComplexManifold R) (hd : localDim R x ≤ δ) :
    ∃ U : Opens R.space, x ∈ U ∧ ∀ z ∈ U, localDim R z ≤ δ := by
  obtain ⟨d,U,W,hU,t⟩ := h.chart x
  rw [Dimension.smooth (R := R) (x := x) (n := d) ⟨U,W,hU,t⟩] at hd
  exact ⟨U,hU,fun z hz => (Dimension.smooth (R := R) (x := z) (n := d) ⟨U,W,hz,t⟩).le.trans hd⟩

theorem CoefficientTransform.point (c : CoefficientTransform A n M C)
    (w : ResolvesMarks d) (hd : localDim R x ≤ ↑(d+1)) : Drops A (n+1) {x} := by
  obtain ⟨U,u,t⟩ := local_dim_open c.manifold hd
  let j := inclusion R U
  have e : ({x} : Set R.space) ⊆ range j.val.base :=
    singleton_subset_iff.mpr ⟨⟨x,u⟩,rfl⟩
  apply Drops.descend j e
  apply (c.restrict j).induction_step w _ (compact_preimage_open j e isCompact_singleton)
  intro y
  rw [← Dimension.open_eq j]
  exact t _ y.property

theorem point_drop (g : IsComplexManifold R) (w : ResolvesMarks d)
    (hd : localDim R x ≤ ↑(d+1)) (o : HasOrder (A.atPoint x) (n+1)) :
    Drops A (n+1) {x} := by
  obtain ⟨T,i,hi,y,N,E,rfl,c⟩ := contact_chart g o
  have v : localDim T y ≤ ↑(d+1) := by rw [← Dimension.open_eq i]; exact hd
  obtain ⟨U,k,u,t⟩ := c.data.point w v
  let j := inclusion T U
  let _ := comp_open j i
  apply Drops.from_range (k := k) (j ≫ i)
  · exact singleton_subset_iff.mpr ⟨⟨y,u (mem_singleton _)⟩,rfl⟩
  rw [FiniteIdeal.pull_comp]
  exact t

theorem point_three (g : IsComplexManifold R) (hd : localDim R x ≤ 3)
    (o : HasOrder (A.atPoint x) (n+1)) : Drops A (n+1) {x} := by
  apply point_drop (d := 2) g _ _ o
  · rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
    exact CleanMaximal.marks (δ := 2) clean_two
  simpa using hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
