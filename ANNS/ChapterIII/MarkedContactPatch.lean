module

public import ANNS.ChapterIII.MarkedContactRegular

/-! # ANNS III.2.71–72. Uniform termination is local along the cosupport -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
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

def FullAt (A : FiniteIdeal R) (n : ℕ) (x : R.space) : Prop :=
  ∃ (S : LocRingSpC) (i : S ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    x ∈ range i.val.base ∧ FullTermination (A.pull i) n

theorem FullTermination.of_local (g : IsComplexManifold R)
    (w : ∀ x ∈ locus A.ideal n, FullAt A n x) : FullTermination A n := by
  constructor
  · intro T π k r D f
    refine ⟨analytic_locus (r.manifold g) D.finite _,?_⟩
    intro y hy
    obtain ⟨S,i,hi,u,v⟩ := w _ (f.follow.loci g hy)
    obtain ⟨L,q,Y,s,d⟩ := f.localize i
    obtain ⟨z,rfl⟩ := Y.above u
    have h := v.smooth d
    rw [FiniteIdeal.locus_pull] at h
    obtain ⟨m,hm⟩ := h.2 z hy
    exact ⟨m,(SmoothLocus.open_iff Y.lift _).mpr hm⟩
  intro K hc
  apply FullBound.compact g hc
  intro x _
  by_cases hx : x ∈ locus A.ideal n
  · obtain ⟨S,i,hi,⟨y,rfl⟩,v⟩ := w x hx
    let _ := remark_2_30 (example_2_31_i (OpenRestriction.manifold i g))
    obtain ⟨C,hC,t⟩ := exists_compact_mem_nhds (show S.space from y)
    obtain ⟨k,u⟩ := v.bound C hC
    exact ⟨k,FullBound.near_open i u t⟩
  exact ⟨0,FullBound.near_off g hx⟩

theorem FullTermination.pull (v : FullTermination A n) (g : IsComplexManifold R)
    (hn : 0 < n) (a : Dense A.ideal.supportᶜ) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : FullTermination (A.pull i) n := by
  constructor
  · intro T π k r D f
    exact v.smooth (r := (Route.chart i).comp r) ⟨A.pull i,rfl,f⟩
  intro W hw
  obtain ⟨k,h⟩ := v.bound _ (hw.image i.val.base.hom.continuous)
  have u := h.pull g a hn v.regular i
  rw [preimage_image_eq W (embedding i).injective] at u
  exact ⟨k,u⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
