module

public import ANNS.ChapterIII.MarkedGiraudLocal

/-! # ANNS III.2.71–72. Giraud's lemma for any smooth centre and any derivative order -/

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
variable {p : Ω}

variable (h : IsComplexManifold R) (u : LocallyFinitelyGenerated I.asModule) (b : Stage π Z)
variable {A B : FiniteIdeal R}

theorem cancel_line {P Q : Ideal (LocalRing R x)}
    (g : Modules.Invertible J.asModule)
    (f : J.atPoint x ^ k * P ≤ J.atPoint x ^ k * Q) : P ≤ Q := by
  obtain ⟨s,hs,he⟩ := ((line_iff.mpr g).pow k).generator x
  change J.atPoint x ^ k = _ at he
  rw [← divide_cancel hs he Q]
  exact fun z hz => mem_divide.mpr fun w hw => f (Ideal.mul_mem_mul hw hz)

include h u

theorem AlongCenter.lower (e : AlongCenter I Z (k+d)) :
    AlongCenter (derivativeIdeal I d) Z k := by
  intro x
  rw [derivative_stalk h u]
  exact jet_estimate _ (e x)

include b

theorem AlongCenter.giraud (e : AlongCenter I Z (k+d)) (y : T.space) :
    (control π Z (derivativeIdeal I d) k).atPoint y ≤
      (derivativeIdeal (control π Z I (k+d)) d).atPoint y := by
  apply cancel_line (k := k) (exceptional_invertible b)
  rw [← (e.lower h u).factors (derivative_finite h u d) b]
  exact giraud_total h b u (e.finite u b) (e.factors u b) y

theorem AlongCenter.order_drop (e : AlongCenter I Z n) (hd : d ≤ n) :
    locus (control π Z I n) (d+1) ⊆ π.val.base ⁻¹' locus I (d+1) := by
  have v := e.finite u b
  rw [locus_eq (RegularCenter.manifold h b) v,locus_eq h u,← extend_support]
  have r : Factors (extendIdeal π I) (exceptional π Z) (n-d+d) (control π Z I n) := by
    rw [Nat.sub_add_cancel hd]
    exact e.factors u b
  intro y hy
  rw [DefiningIdeal.mem_support] at hy ⊢
  exact fun f => hy (top_unique (f.ge.trans
    ((giraud_total h b u v r y).trans Ideal.mul_le_right)))

theorem MaximalOrder.transform (a : MaximalOrder I n) (e : AlongCenter I Z n) :
    MaximalOrder (control π Z I n) n :=
  fun y hy => a (π.val.base y) (e.order_drop h u b le_rfl hy)

theorem AlongCenter.locus_up (e : AlongCenter I Z n) :
    locus (control π Z I n) n ⊆ π.val.base ⁻¹' locus I n := by
  cases n with
  | zero => simp [locus_zero]
  | succ n => exact e.order_drop h u b (Nat.le_succ n)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
