module

public import ANNS.ChapterIII.MarkedSurfacePair

/-! # ANNS III.2.71–72. An open inclusion induces an open inclusion on the closed slice -/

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

theorem extend_matches (I : DefiningIdeal R) (i : S ⟶ R) :
    ClosedChart.Matches I (extendIdeal i I) i := by
  intro L f
  rw [DefiningIdeal.vanishes_stalk,DefiningIdeal.vanishes_stalk]
  refine forall_congr' fun p => ?_
  rw [extended_stalk,Ideal.map_le_iff_le_comap]
  refine iff_of_eq (congrArg (I.atPoint (i.val.base (f.val.base p)) ≤ ·) ?_)
  apply Ideal.ext
  intro z
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change _ ↔ (f ≫ i).val.stalkMap p z = 0
  rw [LocRingSpC.comp_stalk]
  rfl

theorem open_slice (I : DefiningIdeal R) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    ∃ j : (extendIdeal i I).object ⟶ I.object,
      LocallyRingedSpace.IsOpenImmersion j.val ∧
      j ≫ I.inclusionMap = (extendIdeal i I).inclusionMap ≫ i := by
  let J := extendIdeal i I
  let e := ClosedChart.iso I J i (extend_matches I i)
  let l := ClosedChart.incl I i
  let _ := iso_open e.symm
  have le : LocallyRingedSpace.IsOpenImmersion l.val := OpenLift.incl_open _ _
  refine ⟨e.inv ≫ l,comp_open e.symm.hom l,?_⟩
  rw [Category.assoc,show l ≫ I.inclusionMap = e.hom ≫ J.inclusionMap ≫ i from
    (ClosedChart.iso_comp _ _ _ _).symm,← Category.assoc,e.inv_hom_id,Category.id_comp]

theorem FiniteIdeal.slice (M C : FiniteIdeal R) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    ∃ j : (M.pull i).ideal.object ⟶ M.ideal.object,
      LocallyRingedSpace.IsOpenImmersion j.val ∧
      j ≫ M.ideal.inclusionMap = (M.pull i).ideal.inclusionMap ≫ i ∧
      (C.pull i).pull (M.pull i).ideal.inclusionMap = (C.pull M.ideal.inclusionMap).pull j := by
  obtain ⟨j,hj,e⟩ := open_slice M.ideal i
  refine ⟨j,hj,e,?_⟩
  rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,e]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
