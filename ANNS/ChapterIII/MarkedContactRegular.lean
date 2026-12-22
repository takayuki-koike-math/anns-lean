module

public import ANNS.ChapterIII.MarkedContactLocalize

/-! # ANNS III.2.71–72. Uniform termination with smooth full centers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

/-- Every full-center sequence, allowing changes of chart, has smooth final cosupport.
There is a uniform bound for the number of steps needed over each compact set. -/
structure FullTermination (A : FiniteIdeal R) (n : ℕ) : Prop where
  smooth : ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {r : Route π k} {D : FiniteIdeal T},
    r.FullCentres A n D → Smooth T (locus D.ideal n)
  bound : ∀ K : Set R.space, IsCompact K → ∃ k, FullBound A n K k

theorem FullTermination.regular (v : FullTermination A n) : FullRegular A n :=
  by
    intro T π d r D _ f
    exact v.smooth f

theorem FullTermination.start (v : FullTermination A n) (g : IsComplexManifold R) :
    Smooth R (locus A.ideal n) := by
  obtain ⟨r,_,f⟩ := Route.full_id g
  exact v.smooth (f A n)

theorem FullTermination.realize (v : FullTermination A n) (g : IsComplexManifold R)
    (hn : 0 < n) (a : Dense A.ideal.supportᶜ) (hc : IsCompact K) :
    ∃ k, ClearsFull A n K k := by
  obtain ⟨k,t⟩ := v.bound K hc
  exact ⟨k,t.realize g a hn v.regular⟩

theorem FullTermination.surface (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ 2) (hn : 0 < n) (a : MaximalOrder A.ideal n) :
    FullTermination A n := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  refine ⟨?_,fun _ h => a.surface_bound g hd h⟩
  intro T π k r D f
  apply (f.follow.maximum g a).surface_smooth (r.manifold g)
  intro y
  rw [r.localDim g y]
  exact hd _

theorem CoefficientTransform.full_termination (c : CoefficientTransform A n M C)
    (w : Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ)
    (u : FullTermination (C.pull M.ideal.inclusionMap) (factorial (n+1))) :
    FullTermination A (n+1) := by
  constructor
  · intro T π k r D f
    obtain ⟨N,E,q,s,v,_,e⟩ := c.induced_sequence w f
    exact v.smooth_iff.mpr (u.smooth e)
  intro K h
  obtain ⟨k,v⟩ := u.bound _ (M.ideal.presentation.closed.isProperMap.isCompact_preimage h)
  exact ⟨k,c.full_bound w v⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
