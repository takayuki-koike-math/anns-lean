module

public import ANNS.ChapterIII.MarkedPointTailTrace

/-! # ANNS III.2.71–72. Iterating maximal contact to a surface while keeping the entire sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k} {H : FiniteIdeal L}

theorem ContactChart.pull (c : ContactChart A n M C) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    ContactChart (A.pull i) n (M.pull i) (C.pull i) := by
  refine ⟨c.data.restrict i,?_⟩
  rcases c.cases with v|v
  · left
    rw [FiniteIdeal.support_pull,FiniteIdeal.locus_pull]
    exact preimage_mono v
  right
  obtain ⟨j,hj,_,e⟩ := M.slice C i
  rw [e]
  exact (Route.chart_follow _ 1 j).dense v

/-- Successive restrictions of the transformed coefficient ideals to a surface
contact chart. Each intermediate hypersurface can be chosen independently. -/
inductive ContactReduction : {R : LocRingSpC} → FiniteIdeal R → ℕ → Prop
  | surface {R : LocRingSpC} {A M C : FiniteIdeal R} {n : ℕ}
      (c : ContactChart A n M C) (hd : ∀ x, localDim R x ≤ 2) :
      ContactReduction A (n+1)
  | step {R : LocRingSpC} {A M C : FiniteIdeal R} {n : ℕ}
      (c : CoefficientTransform A n M C)
      (v : ContactReduction (C.pull M.ideal.inclusionMap) (factorial (n+1))) :
      ContactReduction A (n+1)

namespace ContactReduction

theorem pull (a : ContactReduction A n) :
    ∀ {S : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
      ContactReduction (A.pull i) n := by
  induction a with
  | surface c hd =>
    intro S i hi
    exact .surface (c.pull i) fun y => (Dimension.open_eq i y).ge.trans (hd _)
  | @step _ _ M C _ c v ih =>
    intro S i hi
    apply step (c.restrict i)
    obtain ⟨j,hj,_,e⟩ := M.slice C i
    rw [e]
    exact ih j

theorem result (a : ContactReduction A n) : RegularMark A n ∧ PointTail A n := by
  induction a with
  | surface c hd =>
    have h := c.data.contact.maximal_succ
    exact ⟨⟨h,FullTermination.surface c.data.manifold hd (Nat.succ_pos _) h⟩,c.point_tail hd⟩
  | step c _ ih =>
    exact ⟨c.regular ih.1,c.point_tail (ih.1.order.dense c.space (FiniteIdeal.finite _)) ih.2⟩

end ContactReduction

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
