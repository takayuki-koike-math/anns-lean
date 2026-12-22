module

public import ANNS.ChapterIII.MarkedFlagDimension

/-! # ANNS III.2.71–72. Reduced intersections descend to the first slice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

open Monomial

def meetSet (F : List (FiniteIdeal R)) : Set R.space :=
  {x | ∀ M ∈ F, x ∈ M.ideal.support}

def meetSum (F : List (FiniteIdeal R)) (x : R.space) : Ideal (LocalRing R x) :=
  ⨆ M ∈ F, M.atPoint x

theorem meetSet_cons (M : FiniteIdeal R) (F : List (FiniteIdeal R)) :
    meetSet (M :: F) = M.ideal.support ∩ meetSet F := by
  ext x
  exact List.forall_mem_cons

theorem meetSum_cons (M : FiniteIdeal R) (F : List (FiniteIdeal R)) (x : R.space) :
    meetSum (M :: F) x = M.atPoint x ⊔ meetSum F x := by
  simp [meetSum,iSup_or,iSup_sup_eq]

theorem meetSet_slice (M : FiniteIdeal R) (F : List (FiniteIdeal R)) :
    meetSet (F.map (fun N => N.pull M.ideal.inclusionMap)) =
      M.ideal.inclusionMap.val.base ⁻¹' meetSet (M :: F) := by
  rw [meetSet_cons,preimage_inter]
  ext y
  exact ⟨fun h => ⟨y.property,(cuts_preimage _ F).le h⟩,
    fun h => (cuts_preimage _ F).ge h.2⟩

theorem meetSum_slice (M : FiniteIdeal R) (F : List (FiniteIdeal R)) (y : M.ideal.base) :
    meetSum (F.map (fun N => N.pull M.ideal.inclusionMap)) y =
    Ideal.map (Pullback.sharp M.ideal.inclusionMap y) (meetSum (M :: F) y.val) := by
  rw [meetSum_cons,Ideal.map_sup,map_self_zero,bot_sup_eq]
  induction F with
  | nil => simp [meetSum]
  | cons N F ih =>
    rw [List.map_cons,meetSum_cons,meetSum_cons,Ideal.map_sup,FiniteIdeal.pull_at,ih]
    rfl

structure RegularIntersection (F : List (FiniteIdeal R)) : Prop where
  smooth : Smooth R (meetSet F)
  codim : PureCodim R (meetSet F) F.length
  ideal : ∀ x ∈ meetSet F, (vanishing R (meetSet F)).atPoint x = meetSum F x

theorem RegularIntersection.slice (g : IsComplexManifold R) (w : SimpleEquation M)
    (u : RegularIntersection (M :: F)) :
    RegularIntersection (F.map (fun N => N.pull M.ideal.inclusionMap)) := by
  have e : meetSet (M :: F) ⊆ M.ideal.support := by
    rw [meetSet_cons]
    exact inter_subset_left
  have c := w.slice_codim g u.smooth (n := F.length) u.codim e
  constructor
  · rw [meetSet_slice]
    exact c.1
  · rw [meetSet_slice,List.length_map]
    exact c.2
  intro y hy
  rw [meetSet_slice] at hy ⊢
  rw [← closed_center M.ideal.presentation (e.trans M.ideal.inclusion_range.ge),extended_stalk,
    u.ideal _ hy,meetSum_slice]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
