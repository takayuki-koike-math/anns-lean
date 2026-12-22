module

public import ANNS.ChapterIII.MarkedRankResult

/-! # ANNS III.2.71–72. The full-center transform of a divisorial cosupport is empty -/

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

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k} {H : FiniteIdeal L}

/-- After one or more full-center blowups the remaining cosupport is discrete,
even on an admissible sequence that includes open restrictions. -/
structure PointTail (A : FiniteIdeal R) (n : ℕ) : Prop where
  discrete : ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {r : Route π k} {D : FiniteIdeal T},
    r.FullCentres A n D → 0 < k → _root_.IsDiscrete (locus D.ideal n)

theorem PointTail.pull (a : PointTail A n) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : PointTail (A.pull i) n := by
  constructor
  intro T π k r D f p
  exact a.discrete (r := (Route.chart i).comp r) ⟨_,rfl,f⟩ (by omega)

theorem PointTail.congr (e : Equivalent A n B m) (h : PointTail B m) :
    PointTail A n := by
  constructor
  intro T π k r D f v
  obtain ⟨E,t,w,_⟩ := e.compare f.follow
  rw [← w]
  exact h.discrete (f.congr e t) v

theorem Route.FullCentres.divisor (g : IsComplexManifold R) (h : SimpleEquation M)
    (f : r.FullCentres M 1 N) (p : 0 < k) : locus N.ideal 1 = ∅ := by
  induction r with
  | chart i => omega
  | @blow _ _ _ Z b =>
    obtain ⟨e,u,rfl⟩ := f
    rw [locus_one] at e
    rw [locus_one,← strict_equation g b h u,strict,e]
    simp
  | @comp _ _ _ π ρ k d r s ih il =>
    obtain ⟨B,f₁,f₂⟩ := f
    by_cases z : 0 < k
    · have v := f₂.follow.loci (r.manifold g)
      rw [ih g h f₁ z,preimage_empty] at v
      exact subset_empty_iff.mp v
    have t : SimpleEquation B :=
      ⟨f₁.follow.invertible g h.invertible,f₁.follow.maximum g h.order⟩
    exact il (r.manifold g) t f₂ (by omega)

theorem SimpleEquation.point_tail (g : IsComplexManifold R)
    (w : SimpleEquation M) : PointTail M 1 := by
  constructor
  intro T π k r N f p
  rw [f.divisor g w p]
  exact isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => (notMem_empty x hx).elim

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
