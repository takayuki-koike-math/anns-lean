module

public import ANNS.ChapterIII.MarkedSurfacePieces
public import ANNS.ChapterIII.MarkedSurfaceHypersurfaces

/-! # ANNS III.2.71–72. Clearing common components first preserves the old boundary -/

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

variable {F₀ : Set R.space} {W' : Set M.ideal.object.space}

theorem SimpleEquation.remove_common (g : IsComplexManifold R) (w : SimpleEquation M)
    (v : AnalyticSubset R Z) :
    ∃ (F : Set R.space) (b : Stage (𝟙 R) F) (a : AlongCenter M.ideal F 1),
      F ⊆ Z ∧ SimpleEquation (M.up b a) ∧
      (M.up b a).ideal.support = closure (M.ideal.support \ Z) := by
  let H := interior (M.ideal.inclusionMap.val.base ⁻¹' Z)
  let F := M.ideal.inclusionMap.val.base '' H
  have c : IsClopen H := open_part (w.manifold g) (analytic_preimage v _)
  have e : F ⊆ Z := (image_mono interior_subset).trans (image_preimage_subset _ _)
  obtain ⟨b,a,t,f⟩ := w.clopen_stage g c
  refine ⟨F,b,a,e,t,f.trans ?_⟩
  exact (outside_open_part M Z).antisymm
    (closure_minimal (sdiff_subset_sdiff Subset.rfl e) (closed_remainder M c.isOpen))

theorem SimpleEquation.clean_of_separate (g : IsComplexManifold R) (w : SimpleEquation M)
    (v : AnalyticSubset R Z)
    (s : ∀ N : FiniteIdeal R, SimpleEquation N →
      N.ideal.support ⊆ closure (N.ideal.support \ Z) → CleanNear g Z N 1 K) :
    CleanNear g Z M 1 K := by
  obtain ⟨F,b,a,e,t,f⟩ := w.remove_common g v
  apply CleanNear.prepend (r := Route.blow b) True.intro (Route.blow_follow b a)
  rw [Route.boundary_blow,union_eq_self_of_subset_right e]
  apply s _ t
  rw [f]
  exact closure_mono (fun _ hx => ⟨subset_closure hx,hx.2⟩)

theorem SimpleEquation.clear (g : IsComplexManifold R) (w : SimpleEquation M)
    (v : Simple R (M.ideal.support ∪ Z)) : Clean g Z M 1 univ 1 := by
  have t : IsClosed (M.ideal.support \ M.ideal.support) := by
    rw [sdiff_self]
    exact isClosed_empty
  obtain ⟨b,a,_,e⟩ := w.component_stage g (w.smooth g) Subset.rfl t
  refine ⟨R,_,Route.blow b,_,True.intro,Route.blow_follow b a,?_,?_⟩
  · rw [Route.boundary_blow,union_comm]
    exact v
  rw [locus_one,e,sdiff_self,image_empty]
  exact empty_subset _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
