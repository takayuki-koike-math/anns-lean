module

public import ANNS.ChapterIII.MarkedTailTransport

/-! # ANNS III.2.71–72. Cleaning the accumulated exceptional divisor without adding a blowup -/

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

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

theorem ClearsFull.clean [Fintype ι] (w : Boundary ℱ) (hn : 0 < n)
    (h : Dense A.ideal.supportᶜ) (t : PointTail A n)
    (v : CompatibleCenter ℱ (locus A.ideal n)) (a : ClearsFull A n K k) :
    Clean w.manifold (selected ℱ Finset.univ) A n K k := by
  obtain ⟨T,π,r,D,p,f,d⟩ := a
  obtain ⟨σ,hσ,ℰ,u,e,_⟩ := f.transport hn h t w v
  exact ⟨T,π,r,D,p,f.follow,by rw [← e]; exact u.simple _,d⟩

theorem RegularMark.adapted [Fintype ι] (a : RegularMark A n)
    (t : PointTail A n) (w : Boundary ℱ) (hn : 0 < n) (hc : IsCompact K)
    (v : CompatibleCenter ℱ (locus A.ideal n)) :
    ∃ k, Clean w.manifold (selected ℱ Finset.univ) A n K k := by
  have h := a.order.dense w.manifold A.finite
  obtain ⟨k,u⟩ := a.termination.realize w.manifold hn h hc
  exact ⟨k,u.clean w hn h t v⟩

theorem RegularMark.clean (g : IsComplexManifold R) (a : RegularMark A n)
    (t : PointTail A n) (hn : 0 < n) (hc : IsCompact K) :
    ∃ k, Clean g ∅ A n K k := by
  obtain ⟨S,q,b,_⟩ := RegularCenter.step g (a.termination.start g)
    (dense_locus (a.order.dense g A.finite) hn)
  have w := Monomial.empty_boundary g
  have e : selected (fun _ : Empty => (∅ : Set R.space)) Finset.univ = ∅ := by
    ext x
    simp [selected]
  have v := a.adapted t w hn hc (w.disjoint_center b (by rw [e]; simp))
  rwa [e] at v

theorem PointTail.clean_near (g : IsComplexManifold R)
    (u : K ∩ locus A.ideal n ⊆ reductionRegion A n) (hn : 0 < n) (hc : IsCompact K) :
    CleanNear g ∅ A n K := by
  obtain ⟨U,v,a,t⟩ := reduction_near g u
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact v
  obtain ⟨_,z⟩ := a.clean (OpenRestriction.manifold i g) t hn (compact_preimage_open i e hc)
  apply CleanNear.descend i e
  rw [preimage_empty]
  exact z.near

theorem clean_rank (g : IsComplexManifold R)
    (u : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest g A n x) (hc : IsCompact K) :
    CleanNear g ∅ A (n+1) K :=
  PointTail.clean_near g (fun x hx => (u x hx).reduction hx.2) (Nat.succ_pos n) hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
