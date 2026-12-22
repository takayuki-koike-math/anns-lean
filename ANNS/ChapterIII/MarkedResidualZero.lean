module

public import ANNS.ChapterIII.MarkedResidualFollow

/-! # ANNS III.2.71–72. Resolving the monomial case over the remaining order locus -/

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
open Monomial Threshold
variable [Fintype ι] {ℱ : ι → Set R.space} {v : Boundary ℱ} {u : ι → ℕ}
    [Fintype σ] {ℰ : σ → Set T.space} {w : Boundary ℰ}

theorem Route.Follow.multiply (f : r.Follow A n D) (B : FiniteIdeal R) :
    r.Follow (A * B) n (D * B.pull π) :=
  f.mul (r.zero B)

theorem projected_unit (g : IsComplexManifold R) (f : r.Follow A n D)
    (e : ∀ x ∈ K, x ∈ locus (A * B).ideal n → B.atPoint x = ⊤)
    (a : π.val.base '' locus D.ideal n ⊆ Kᶜ) :
    π.val.base '' locus (D * B.pull π).ideal n ⊆ Kᶜ := by
  rintro _ ⟨y,hy,rfl⟩ z
  have ht := e _ z ((f.multiply B).loci g hy)
  apply a _ z
  refine ⟨y,?_,rfl⟩
  change (D * B.pull π).atPoint y ≤ _ ^ n at hy
  rwa [FiniteIdeal.mul_at,FiniteIdeal.pull_at,ht,Ideal.map_top,← Ideal.one_eq_top,mul_one] at hy

theorem Threshold.ClearsWith.mul_unit (a : ClearsWith v A n K k)
    (e : ∀ x ∈ K, x ∈ locus (A * B).ideal n → B.atPoint x = ⊤) :
    ClearsWith v (A * B) n K k := by
  obtain ⟨T,π,r,D,σ,_,F,w,p,f,t,g⟩ := a
  exact ⟨T,π,r,_,σ,_,F,w,p,f.multiply B,t,projected_unit v.manifold f e g⟩

theorem ResidualBound.finish (a : ResidualBound A n B 0)
    (e : A = Threshold.single v u * B) (hn : 0 < n) :
    ∃ k, ClearsWith v A n univ k := by
  obtain ⟨k,f⟩ := Threshold.resolve v u hn
  subst A
  exact ⟨k,f.mul_unit (fun _ _ hx => a.zero hx)⟩

theorem ResidualBound.empty (a : ResidualBound A n A 0) (hn : 0 < n) :
    locus A.ideal n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have v := (locus_one A.ideal).le (locus_anti A.ideal hn hx)
  exact A.ideal.mem_support.mp v (a.zero hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
