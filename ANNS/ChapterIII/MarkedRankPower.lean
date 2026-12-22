module

public import ANNS.ChapterIII.MarkedRankClasses

/-! # ANNS III.2.71–72. Recovering linear classes by differentiating a power inclusion -/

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

theorem FiniteIdeal.last_linear (g : IsComplexManifold R) (u : M ^ (n+1) ≤ A)
    {z : LocalRing R x} (e : z ∈ M.atPoint x)
    (hz : z ∉ maximalIdeal (LocalRing R x) ^ 2) :
    z ∈ (A.derived g n).atPoint x := by
  obtain ⟨T,i,hi,B,y,rfl,c,f,t⟩ := realize_linear g e hz
  have a : B ^ (n+1) ≤ A.pull i := by
    apply (pow_le f _).trans
    rw [← pull_pow]
    exact pull_le i u
  have v := (c.contact_of_power (OpenRestriction.manifold i g) a).inside y
  rw [t,← derived_open g,pull_at,Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_bijective _ (show Function.Bijective (Pullback.sharp i y) from (openStalk i y).bijective),
    Ideal.span_singleton_le_iff_mem] at v
  exact v

theorem LinearRankAtLeast.last_power (g : IsComplexManifold R)
    (u : M ^ (n+1) ≤ A) (v : LinearRankAtLeast (M.atPoint x) d) :
    LinearRankAtLeast ((A.derived g n).atPoint x) d :=
  IndependentClasses.monotone v (fun _ e hz => FiniteIdeal.last_linear g u e hz)

theorem LinearRankAtLeast.restrict (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : S.space} (v : LinearRankAtLeast (A.atPoint (i.val.base y)) d) :
    LinearRankAtLeast ((A.pull i).atPoint y) d := by
  rw [FiniteIdeal.pull_at]
  exact v.map _ (openStalk i y).bijective

def FiniteIdeal.rankAtLeast (A : FiniteIdeal R) (x : R.space) (d : ℕ) : Prop :=
  LinearRankAtLeast (A.atPoint x) d

theorem FiniteIdeal.rank_quotient (A : FiniteIdeal R) (π : T ⟶ R) (y : T.space)
    (hf : Function.Surjective (Pullback.sharp π y))
    (v : IndependentClasses (A.atPoint (π.val.base y))
      (maximalIdeal (LocalRing R (π.val.base y)) ^ 2 ⊔ RingHom.ker (Pullback.sharp π y)) d) :
    (A.pull π).rankAtLeast y d := by
  have u := v.map _ hf le_sup_right
  have w : Ideal.map (Pullback.sharp π y) (RingHom.ker (Pullback.sharp π y)) = ⊥ := by
    apply le_bot_iff.mp
    rw [Ideal.map_le_iff_le_comap,← RingHom.ker_eq_comap_bot]
  rw [Ideal.map_sup,Ideal.map_pow,map_maximalIdeal_of_surjective _ hf,w,sup_bot_eq] at u
  rw [rankAtLeast,pull_at]
  exact u

theorem FiniteIdeal.rank_slice (M A : FiniteIdeal R) (y : M.ideal.base)
    (v : IndependentClasses (A.atPoint y.val)
      (maximalIdeal (LocalRing R y.val) ^ 2 ⊔ M.atPoint y.val) d) :
    (A.pull M.ideal.inclusionMap).rankAtLeast y d := by
  apply A.rank_quotient _ _ (ClosedEmbedding.surjective M.ideal.presentation y)
  exact (show RingHom.ker (Pullback.sharp M.ideal.inclusionMap y) = M.atPoint y.val from
    M.ideal.germRestrict_ker y).symm ▸ v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
