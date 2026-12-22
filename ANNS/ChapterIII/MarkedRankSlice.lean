module

public import ANNS.ChapterIII.MarkedRankPower

/-! # ANNS III.2.71–72. Prescribe one independent germ as contact and keep all remaining directions on its trace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

theorem FiniteIdeal.rank_contact (g : IsComplexManifold R)
    (hx : x ∈ locus A.ideal (n+1)) (u : (A.derived g n).rankAtLeast x (d+1)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
       (M : FiniteIdeal T) (p : M.ideal.base), i.val.base p.val = x ∧
       Contact (OpenRestriction.manifold i g) (A.pull i) n M ∧
       (((A.pull i).derived (OpenRestriction.manifold i g) n).pull
         M.ideal.inclusionMap).rankAtLeast p d := by
  obtain ⟨z,hz,e,w⟩ := (show IndependentClasses ((A.derived g n).atPoint x)
    (maximalIdeal (LocalRing R x) ^ 2) (d+1) from u)
  obtain ⟨T,i,hi,M,y,rfl,t,f⟩ := prescribe_contact g hz e
  have m := CoefficientTransform.start t
  have hy : y ∈ M.ideal.support := by
    apply m.subset
    rwa [FiniteIdeal.locus_pull,mem_preimage]
  let p : M.ideal.base := ⟨y,hy⟩
  refine ⟨T,i,hi,M,p,rfl,t,FiniteIdeal.rank_slice M _ p ?_⟩
  have h : Function.Bijective (Pullback.sharp i y) := (openStalk i y).bijective
  have a := w.map _ h.surjective (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h.injective]
    exact bot_le)
  rw [Ideal.map_sup,Ideal.map_pow,map_maximalIdeal_of_surjective _ h.surjective] at a
  change IndependentClasses _ (maximalIdeal (LocalRing T y) ^ 2 ⊔ M.atPoint y) d
  rw [← FiniteIdeal.derived_open g,FiniteIdeal.pull_at,f]
  exact a

theorem FiniteIdeal.trace_rank (g : IsComplexManifold R)
    (h : factorial (n+1) = m+1) (p : M.ideal.object.space) (w : SimpleEquation M)
    (v : ((A.derived g n).pull M.ideal.inclusionMap).rankAtLeast p d) :
    (((A.coefficient g n).pull M.ideal.inclusionMap).derived (w.manifold g) m).rankAtLeast p d := by
  have e := FiniteIdeal.last_power (A := A) (n := n) g le_rfl
  have t := FiniteIdeal.pull_le M.ideal.inclusionMap e
  rw [FiniteIdeal.pull_pow,h] at t
  exact LinearRankAtLeast.last_power (w.manifold g) t v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
