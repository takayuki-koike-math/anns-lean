module

public import ANNS.ChapterIII.MarkedSurfaceEquation

/-! # ANNS III.2.71–72. A reduction to smooth divisors relative to an existing simple boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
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

theorem CleanNear.congr (v : CleanNear h Z A n K) (e : Equivalent A n A' m) :
    CleanNear h Z A' m K := by
  obtain ⟨U,k,hU,w⟩ := v
  let j := inclusion R U
  exact ⟨U,k,hU,w.congr (Equivalent.tail e (Route.chart_follow A n j)
    (Route.chart_follow A' m j))⟩

def CleanHypersurfaces (δ : Dimension.Value) : Prop :=
  ∀ {R : LocRingSpC} (g : IsComplexManifold R)
    {Z : Set R.space} {M : FiniteIdeal R} {K : Set R.space},
    Simple R Z → (∀ x, localDim R x ≤ δ) → IsCompact K → SimpleEquation M →
      CleanNear g Z M 1 K

theorem CleanMaximal.hypersurfaces (p : CleanMaximal δ) : CleanHypersurfaces δ :=
  by
  intro R g Z M K z hd hc w
  exact p g z hd hc (by decide) w.order

theorem CleanHypersurfaces.pure (p : CleanHypersurfaces δ) (g : IsComplexManifold R)
    (z : Simple R Z) (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K)
    (hn : 0 < n) (a : MaximalOrder A.ideal n)
    (w : Smooth R (locus A.ideal n)) (e : PureCodim R (locus A.ideal n) 1) :
    CleanNear g Z A n K := by
  obtain ⟨M,b,f⟩ := simple_support g w e
  exact (p g z hd hc b).congr (Equivalent.symm (simple_equiv g a hn b f))

theorem CleanHypersurfaces.window (p : CleanHypersurfaces δ) (g : IsComplexManifold R)
    (z : Simple R Z) (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K)
    (hn : 0 < n) (a : MaximalOrder A.ideal n)
    (w : Smooth R (locus A.ideal n))
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (t : K ⊆ range j.val.base) (v : ∀ y, j.val.base y ∉ Higher A n) :
    CleanNear g Z A n K := by
  have d : ∀ y, localDim S y ≤ δ := by
    intro y
    rw [← Dimension.open_eq j]
    exact hd _
  have u : PureCodim S (locus (A.pull j).ideal n) 1 := by
    intro y hy
    by_contra f
    have b : y ∈ Higher (A.pull j) n := ⟨hy,f⟩
    rw [higher_pull] at b
    exact v y b
  have s : Smooth S (locus (A.pull j).ideal n) := by
    rw [A.locus_pull]
    exact smooth_pull j w
  exact CleanNear.descend j t (CleanHypersurfaces.pure (A := A.pull j) p
    (OpenRestriction.manifold j g) (OpenRestriction.simple j z) d
    (compact_preimage_open j t hc) hn (a.pull j) s u)

theorem CleanHypersurfaces.above (p : CleanHypersurfaces δ) (g : IsComplexManifold R)
    (z : Simple R Z) (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K)
    (hn : 0 < n) (a : MaximalOrder A.ideal n)
    (w : Smooth R (locus A.ideal n)) (e : Higher A n ⊆ Kᶜ) :
    CleanNear g Z A n K := by
  let U : Opens R.space := ⟨_,(higher_closed g w).isOpen_compl⟩
  let j := inclusion R U
  have t : K ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact fun _ hx h => e h hx
  exact CleanHypersurfaces.window p g z hd hc hn a w j t (fun y => y.property)

theorem CleanHypersurfaces.surface (p : CleanHypersurfaces 2) : CleanMaximal 2 := by
  intro R g Z A n K z hd hc hn a
  obtain ⟨n,rfl⟩ : ∃ d, n=d+1 := ⟨n-1,by omega⟩
  obtain ⟨T,π,k,r,D,u,t,b,w⟩ := a.surface_divisorial g hd z hc hn
  apply CleanNear.prepend u t
  have v : ∀ y, localDim T y ≤ 2 := by
    intro y
    rw [r.localDim g]
    exact hd _
  have f := t.maximum g a
  exact CleanHypersurfaces.above p (r.manifold g) b v
    ((Route.proper u).isCompact_preimage hc) hn f
    (f.surface_smooth (r.manifold g) v) (fun y hy => w ⟨y,hy,rfl⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
