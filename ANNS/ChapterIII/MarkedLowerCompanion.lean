module

public import ANNS.ChapterIII.MarkedDecreaseMark

/-! # ANNS III.2.71–72. Eliminating the product when the residual mark dominates the original mark -/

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

theorem lower_locus (v : n ≤ m) (M B : FiniteIdeal R) :
    locus B.ideal m ⊆ locus (M*B).ideal n := by
  intro x hx
  apply locus_anti _ v
  rw [← Nat.zero_add m]
  exact product_locus (n := 0) (by
    change M.atPoint x ≤ _ ^ 0
    rw [pow_zero,Ideal.one_eq_top]
    exact le_top) hx

theorem lower_companion (g : IsComplexManifold R) (hn : 0 < n) (v : n ≤ m)
    (M B : FiniteIdeal R) :
    Equivalent ((M*B).mix n B m) (n*m) B m := by
  have hm := hn.trans_le v
  intro T π k r Y
  have e (D E : FiniteIdeal T) :
      locus ((D*E).mix n E m).ideal (n*m) = locus E.ideal m := by
    rw [FiniteIdeal.locus_mix (r.manifold g) hn hm,inter_eq_right]
    exact lower_locus v _ _
  constructor
  · rintro ⟨F,f,rfl⟩
    obtain ⟨D,E,a,b,rfl⟩ := f.split_mix g hn hm
    rw [b.factor_lower g v a]
    exact ⟨E,b,(e _ E).symm⟩
  rintro ⟨E,w,rfl⟩
  exact ⟨_,(w.multiply_lower g v M).mix w,e _ _⟩

theorem ResidualBound.lower_maximal (a : ResidualBound (M*B) n B m)
    (v : n ≤ m) : MaximalOrder B.ideal m :=
  fun x hx => a x (lower_locus (v.trans (Nat.le_succ m)) M B hx) hx

theorem ResidualBound.higher_maximal (a : ResidualBound (M*B) (n+m) B m)
    (h : IsComplexManifold R) (hn : 0 < n) (hm : 0 < m) :
    MaximalOrder (M.mix n B m).ideal (n*m) :=
  (show ResidualBound M n B m from fun x hx t =>
    a x (product_locus hx (locus_anti _ (Nat.le_succ _) t)) t).maximal h hn hm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
