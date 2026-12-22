module

public import ANNS.ChapterIII.MarkedDropSeparate

/-! # ANNS III.2.71–72. Smoothness and codimension after slicing by a containing smooth divisor -/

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

theorem inside_dimension (e : SmoothLocus.At R Z x n) :
    ofGerm R x (setGerm R x Z) = ↑n := by
  obtain ⟨p,rfl,t⟩ := e
  rw [← closed_germ Z p]
  exact Dimension.smooth t

theorem SimpleEquation.slice_codim (g : IsComplexManifold R) (w : SimpleEquation M)
    (u : Smooth R Z) (a : PureCodim R Z (n+1)) (e : Z ⊆ M.ideal.support) :
    Smooth M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' Z) ∧
    PureCodim M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' Z) n := by
  let W := M.ideal.inclusionMap.val.base ⁻¹' Z
  have v : M.ideal.j '' W = Z :=
    image_preimage_eq_of_subset (e.trans M.ideal.inclusion_range.ge)
  have point (y : M.ideal.base) (hy : y ∈ W) :
      (∃ d, SmoothLocus.At M.ideal.object W y d) ∧
      Codimension.atPoint M.ideal.object W y = n := by
    obtain ⟨d,t⟩ := u.2 y.val hy
    have h := (SmoothLocus.closed_iff M.ideal W y (n := d)).mp (v.symm ▸ t)
    obtain ⟨k,hk⟩ := (w.divisor_at g y.property).1
    have f := a y.val hy
    rw [atPoint_eq (Dimension.smooth hk.1) (inside_dimension t)] at f
    refine ⟨⟨d,h⟩,?_⟩
    rw [atPoint_eq (Dimension.smooth (w.dim g y hk.1)) (inside_dimension h)]
    omega
  exact ⟨⟨analytic_preimage u.1 _,fun y hy => (point y hy).1⟩,fun y hy => (point y hy).2⟩

theorem map_self_zero (M : FiniteIdeal R) (p : M.ideal.base) :
    Ideal.map (Pullback.sharp M.ideal.inclusionMap p) (M.atPoint p.val) = ⊥ := by
  apply le_bot_iff.mp
  rw [Ideal.map_le_iff_le_comap,← RingHom.ker_eq_comap_bot]
  exact (M.ideal.germRestrict_ker p).ge

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
