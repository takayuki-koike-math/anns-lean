module

public import ANNS.ChapterIII.MarkedDropNear

/-! # ANNS III.2.71–72. Extending a neighbourhood of the compact trace to a window in the ambient manifold -/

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

theorem FiniteIdeal.extend_window (M : FiniteIdeal R) (V : Opens M.ideal.object.space)
    (v : M.ideal.inclusionMap.val.base ⁻¹' K ⊆ (V : Set M.ideal.object.space)) :
    ∃ U : Opens R.space, K ⊆ U ∧ M.ideal.inclusionMap.val.base ⁻¹' (U : Set R.space) ⊆ (V : Set M.ideal.object.space) := by
  let F := M.ideal.inclusionMap.val.base '' (V : Set M.ideal.object.space)ᶜ
  have h : IsClosed F := M.ideal.presentation.closed.isClosedMap _ V.isOpen.isClosed_compl
  refine ⟨⟨_,h.isOpen_compl⟩,?_,?_⟩
  · rintro _ hx ⟨p,hp,rfl⟩
    exact hp (v hx)
  exact fun y hy => Classical.byContradiction fun e => hy ⟨y,e,rfl⟩

theorem FiniteIdeal.slice_clears (M C : FiniteIdeal R) {V₁ : Opens M.ideal.object.space}
    (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Clears ((C.pull M.ideal.inclusionMap).pull (inclusion M.ideal.object V₁)) n univ k)
    (e : M.ideal.inclusionMap.val.base ⁻¹' range i.val.base ⊆ (V₁ : Set M.ideal.object.space)) :
    Clears ((C.pull i).pull (M.pull i).ideal.inclusionMap) n univ k := by
  obtain ⟨j,hj,t,w⟩ := M.slice C i
  rw [w]
  apply a.smaller (inclusion M.ideal.object V₁) j
  rw [OpenLift.incl_range]
  rintro _ ⟨p,rfl⟩
  apply e
  change (j ≫ M.ideal.inclusionMap).val.base p ∈ range i.val.base
  rw [t]
  exact mem_range_self ((M.pull i).ideal.inclusionMap.val.base p)

theorem CoefficientTransform.drops (c : CoefficientTransform A n M C)
    (w : Drops (C.pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K)) : Drops A (n+1) K := by
  obtain ⟨V,k,v,f⟩ := w
  obtain ⟨U,u,t⟩ := M.extend_window V v
  refine ⟨U,k,u,(c.restrict (inclusion R U)).global ?_⟩
  exact M.slice_clears _ _ f (by rwa [OpenLift.incl_range])

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
