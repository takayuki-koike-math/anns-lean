module

public import ANNS.ChapterIII.MarkedResidualSplit

/-! # ANNS III.2.71–72. The mixed problem and the usual companion have precisely the same admissible sequences -/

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

theorem ResidualBound.companion (a : ResidualBound (M*B) (n+m) B m)
    (g : IsComplexManifold R) (hn : 0 < n) (hm : 0 < m) :
    Equivalent ((M*B).mix (n+m) B m) ((n+m)*m) (M.mix n B m) (n*m) := by
  have hp : 0 < n+m := by omega
  intro T π k r Y
  constructor
  · rintro ⟨F,f,rfl⟩
    obtain ⟨D,E,v,w,rfl⟩ := f.split_mix g hp hm
    obtain ⟨N,u,rfl⟩ := a.split g v w
    refine ⟨_,u.mix w,?_⟩
    rw [FiniteIdeal.locus_mix (r.manifold g) hn hm,FiniteIdeal.locus_mix (r.manifold g) hp hm,
      (a.follow g v w).inter (r.manifold g)]
  rintro ⟨F,f,rfl⟩
  obtain ⟨N,E,v,w,rfl⟩ := f.split_mix g hn hm
  refine ⟨_,(v.mul w).mix w,?_⟩
  rw [FiniteIdeal.locus_mix (r.manifold g) hn hm,FiniteIdeal.locus_mix (r.manifold g) hp hm,
    (a.follow g (v.mul w) w).inter (r.manifold g)]

theorem ResidualBound.equal_mark (a : ResidualBound (M*B) n B n)
    (g : IsComplexManifold R) (hn : 0 < n) :
    Equivalent ((M*B).mix n B n) (n*n) B n := by
  intro T π k r Y
  have e (D E : FiniteIdeal T) :
      locus ((D*E).mix n E n).ideal (n*n) = locus E.ideal n := by
    rw [FiniteIdeal.locus_mix (r.manifold g) hn hn,inter_eq_right]
    intro x hx
    rw [← Nat.zero_add n]
    exact product_locus (n := 0) (by
      change D.atPoint x ≤ _ ^ 0
      rw [pow_zero,Ideal.one_eq_top]
      exact le_top) hx
  constructor
  · rintro ⟨F,f,rfl⟩
    obtain ⟨D,E,v,w,rfl⟩ := f.split_mix g hn hn
    obtain ⟨N,u,rfl⟩ := a.split_le g v w le_rfl
    exact ⟨E,w,(e N E).symm⟩
  rintro ⟨E,w,rfl⟩
  have v := (r.zero M).mul w
  rw [Nat.zero_add] at v
  exact ⟨_,v.mix w,e _ _⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
