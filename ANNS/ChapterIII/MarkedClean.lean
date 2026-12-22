module

public import ANNS.ChapterIII.MarkedThresholdBoundarySupport

/-! # ANNS III.2.71–72. Resolving a marked ideal while asking only for simple normal crossings at the end -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

def Clean (h : IsComplexManifold R) (Z : Set R.space) (A : FiniteIdeal R)
    (n : ℕ) (K : Set R.space) (k : ℕ) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
    r.Unrestricted ∧ r.Follow A n D ∧ Simple T (r.boundary h Z) ∧
      π.val.base '' locus D.ideal n ⊆ Kᶜ

def CleanNear (h : IsComplexManifold R) (Z : Set R.space) (A : FiniteIdeal R)
    (n : ℕ) (K : Set R.space) : Prop :=
  ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
    Clean (OpenRestriction.manifold (inclusion R U) h) ((inclusion R U).val.base ⁻¹' Z)
      (A.pull (inclusion R U)) n univ k

namespace Clean

theorem clears (a : Clean h Z A n K k) : Clears A n K k := by
  obtain ⟨T,π,r,D,u,t,_,w⟩ := a
  exact ⟨T,π,r,D,u,t,w⟩

theorem mono (a : Clean h Z A n K k) (e : Z₀ ⊆ K) : Clean h Z A n Z₀ k := by
  obtain ⟨T,π,r,D,u,t,b,w⟩ := a
  exact ⟨T,π,r,D,u,t,b,w.trans (compl_subset_compl.mpr e)⟩

theorem start (s : Simple R Z) (a : locus A.ideal n ⊆ Kᶜ) :
    Clean h Z A n K 0 := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  refine ⟨R,_,.chart (𝟙 R),A,iso_over (example_2_31_i h) (example_2_31_i h)
    (Components.manifold_reduced h) (Components.manifold_reduced h) (Iso.refl R),
    A.pull_id.symm,?_,?_⟩
  · rw [Route.boundary_chart]
    exact s
  rintro _ ⟨x,hx,rfl⟩
  exact a hx

theorem prepend (p : r.Unrestricted) (t : r.Follow A n D)
    (a : Clean (r.manifold h) (r.boundary h Z) D n (π.val.base ⁻¹' K) d) :
    Clean h Z A n K (k+d) := by
  obtain ⟨S,ρ,s,P,v,f,b,w⟩ := a
  refine ⟨S,_,r.comp s,P,⟨p,v⟩,t.comp f,by rwa [Route.boundary_comp],?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact w ⟨x,hx,rfl⟩

theorem congr (a : Clean h Z A n K k) (e : Equivalent A n A' m) :
    Clean h Z A' m K k := by
  obtain ⟨T,π,r,D,u,t,b,w⟩ := a
  obtain ⟨E,g,z,_⟩ := e.compare t
  exact ⟨T,π,r,E,u,g,b,by rwa [z]⟩

end Clean

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
