module

public import ANNS.ChapterIII.MarkedGiraud
public import ANNS.ChapterIII.SmoothEquation

/-! # ANNS III.2.71–72. Exact orders above a smooth centre and the twice-the-mark test -/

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
open SurfaceDescent

theorem order_test {D : Ideal (LocalRing R x)} (v : HasOrder D m) :
    D ≤ maximalIdeal (LocalRing R x) ^ n ↔ n ≤ m :=
  ⟨fun e => le_of_not_gt fun t => v.sharp (e.trans (Ideal.pow_le_pow_right t)),
    fun a => v.bound.trans (Ideal.pow_le_pow_right a)⟩

include h b

theorem exceptional_order (hy : π.val.base y ∈ Z) :
    HasOrder ((exceptional π Z).atPoint y) 1 := by
  have g := RegularCenter.smooth h b
  have w : Codimension.Hypersurface T (π.val.base ⁻¹' Z) :=
    ⟨RegularCenter.manifold h b,g.1,RegularCenter.codim h b⟩
  rw [exceptional_reduced b h]
  refine ⟨?_,Along.not_in_square w (SmoothLocus.regularPart_iff.mpr (g.2 y hy))⟩
  rw [pow_one]
  exact le_maximalIdeal ((vanishing _ _).mem_support.mp ((support_vanishing g.1).ge hy))

theorem transformed_order (a : AlongCenter A.ideal Z n) (hy : π.val.base y ∈ Z) (k : ℕ) :
    y ∈ locus (A.up b a).ideal k ↔ y ∈ locus (A.pull π).ideal (n+k) := by
  have v := RegularCenter.manifold h b
  let _ := ((corollary_2_5 v).2 y).1
  change (A.up b a).atPoint y ≤ _ ^ k ↔ (A.pull π).atPoint y ≤ _ ^ (n+k)
  by_cases z : (A.up b a).atPoint y = ⊥
  · rw [FiniteIdeal.total b a,z,Ideal.mul_bot]
    exact iff_of_true bot_le bot_le
  obtain ⟨d,hd⟩ := has_order z
  rw [order_test hd,order_test (order_total v b a hd (exceptional_order h b hy)),
    Nat.add_le_add_iff_left]

theorem twice (a : AlongCenter A.ideal Z n) (hy : π.val.base y ∈ Z) :
    y ∈ locus (A.up b a).ideal n ↔ y ∈ locus (A.pull π).ideal (2*n) := by
  rw [two_mul]
  exact transformed_order h b a hy n

theorem twice_bound (a : AlongCenter A.ideal Z n) (t : MaximalOrder A.ideal n)
    (hy : π.val.base y ∈ Z) : y ∉ locus (A.pull π).ideal (2*n+1) := by
  rw [two_mul,Nat.add_assoc,← transformed_order h b a hy]
  exact t.transform h A.finite b a y

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
