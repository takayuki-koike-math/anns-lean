module

public import ANNS.ChapterIII.MarkedEmbeddingBound

/-! # ANNS III.2.71–72. Embedding dimension of the closed subspace and linear rank in the ambient space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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

variable [IsLocalRing O] [IsNoetherianRing O]

/-- At most m generators for the maximal ideal of a local analytic ring. -/
def EmbeddingAtMost (R : LocRingSpC) (x : R.space) (m : ℕ) : Prop :=
  ∃ t : Fin m → LocalRing R x, maximalIdeal (LocalRing R x) = Ideal.span (range t)

theorem EmbeddingAtMost.lifts {p : I.base} (v : EmbeddingAtMost I.object p m) :
    ∃ t : Fin m → LocalRing R p.val, maximalIdeal (LocalRing R p.val) =
      Ideal.span (range t) ⊔ I.atPoint p.val := by
  obtain ⟨b,hb⟩ := v
  choose t ht using fun i => I.germRestrict_surjective p (b i)
  have he : I.germRestrict p ∘ t = b := funext ht
  let := I.local_stalk p
  have e : Ideal.map (I.germRestrict p) (Ideal.span (range t)) =
      maximalIdeal (I.presheaf.stalk p) := by
    rw [Ideal.map_span,← Set.range_comp,he]
    exact hb.symm
  have eq := congrArg (Ideal.comap (I.germRestrict p)) e
  rw [Ideal.comap_map_of_surjective _ (I.germRestrict_surjective p),
    ← RingHom.ker_eq_comap_bot,I.germRestrict_ker] at eq
  exact ⟨t,(I.comap_maximalIdeal p).symm.trans eq.symm⟩

theorem EmbeddingAtMost.linear_rank (g : IsComplexManifold R) {p : I.base}
    (v : EmbeddingAtMost I.object p m) (hd : ↑(m+d) ≤ localDim R p.val) :
    LinearRankAtLeast (I.atPoint p.val) d := by
  let := ((corollary_2_5 g).2 p.val).1
  obtain ⟨t,ht⟩ := v.lifts
  exact LinearRankAtLeast.of_generators t ht hd

theorem EmbeddingAtMost.linear_test (g : IsComplexManifold R) {p : I.base}
    (v : EmbeddingAtMost I.object p 1) (hd : 2 ≤ localDim R p.val) :
    LinearTest I p.val := by
  obtain ⟨r,w⟩ := g.chart p.val
  have e := Dimension.smooth (R := R) (x := p.val) (n := r) w
  rw [e] at hd
  have h : 2 ≤ r := by exact_mod_cast hd
  refine ⟨r-2,?_,v.linear_rank g ?_⟩
  · rw [e]
    exact_mod_cast (show r ≤ r-2+2 by omega)
  rw [e]
  exact_mod_cast (show 1+(r-2+1) ≤ r by omega)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
