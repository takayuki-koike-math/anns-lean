module

public import ANNS.ChapterIII.MarkedRankLift

/-! # ANNS III.2.71–72. A first-jet rank test at one point in arbitrary dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2850000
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

variable {O O' : Type} [CommRing O] [CommRing O'] {I₀ J₀ P₀ : Ideal O} {I₁ : Ideal O'}

theorem FiniteIdeal.rank_maximum (g : IsComplexManifold R)
    (u : (A.derived g n).rankAtLeast x (d+1)) : x ∉ locus A.ideal (n+1+1) := by
  rw [show n+1+1=2+n by omega,← A.derived_locus g (by decide : 0 < 2) n]
  exact IndependentClasses.first (I₀ := (A.derived g n).atPoint x)
    (P₀ := maximalIdeal (LocalRing R x) ^ 2) (d := d) u

theorem regular_surface_at (g : IsComplexManifold R) (hn : 0 < n)
    (hd : localDim R x ≤ 2) (h : x ∉ locus A.ideal (n+1)) :
    x ∈ regularRegion A n := by
  obtain ⟨U,v,u⟩ := local_dim_open g hd
  let V : Opens R.space := ⟨_,(analytic_closed (analytic_locus g A.finite (n+1))).isOpen_compl⟩
  let i := inclusion R (U ⊓ V)
  have a : MaximalOrder (A.pull i).ideal n :=
    (MaximalOrder.restrict_iff (U ⊓ V)).mpr inter_subset_right
  refine ⟨_,i,OpenLift.incl_open _ _,⟨⟨x,v,h⟩,rfl⟩,a,
    FullTermination.surface (OpenRestriction.manifold i g) ?_ hn a⟩
  intro y
  rw [← Dimension.open_eq i]
  exact u _ y.property.1

theorem SimpleEquation.slice_bound (g : IsComplexManifold R) (w : SimpleEquation M)
    (p : M.ideal.base) (h : localDim R p.val ≤ ↑(d+1)) :
    localDim M.ideal.object p ≤ ↑d := by
  obtain ⟨k,hk⟩ := (w.divisor_at g p.property).1
  rw [Dimension.smooth hk.1] at h
  have u : k+1 ≤ d+1 := by exact_mod_cast h
  rw [Dimension.smooth (w.dim g p hk.1)]
  exact_mod_cast Nat.le_of_succ_le_succ u

theorem regular_rank (g : IsComplexManifold R)
    (hx : x ∈ locus A.ideal (n+1))
    (hd : localDim R x ≤ ↑(d+2))
    (u : (A.derived g n).rankAtLeast x (d+1)) :
    x ∈ regularRegion A (n+1) := by
  induction d generalizing R n with
  | zero =>
    exact regular_surface_at g (Nat.succ_pos _) (by simpa using hd)
      (FiniteIdeal.rank_maximum g u)
  | succ d ih =>
    obtain ⟨T,i,hi,M,p,rfl,t,v⟩ := FiniteIdeal.rank_contact g hx u
    have c := CoefficientTransform.start t
    apply regularRegion_image i
    apply c.regular_at p
    obtain ⟨l,e⟩ : ∃ l, factorial (n+1) = l+1 :=
      ⟨factorial (n+1)-1,by have := factorial_pos (n+1); omega⟩
    rw [e]
    apply ih c.space _ _ (FiniteIdeal.trace_rank (OpenRestriction.manifold i g) e p
      t.toSimpleEquation v)
    · rw [← e,c.trace,FiniteIdeal.locus_pull]
      exact hx
    apply t.toSimpleEquation.slice_bound (OpenRestriction.manifold i g)
    rw [← Dimension.open_eq i]
    exact hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
