module

public import ANNS.ChapterIII.MarkedMaximum

/-! # ANNS III.2.71–72. Order of products, powers and total transforms -/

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

open ANNS.ChapterIII.VanishingOrder SurfaceDescent
variable {A B : FiniteIdeal R} {K : Set R.space}

variable {D P : Ideal (LocalRing R x)}

theorem achieves (a : HasOrder D n) : ∃ u ∈ D, pointOrder u = n := by
  by_contra! hx
  exact a.sharp fun u hu => le_pointOrder.mp
    (next_iff.mpr (lt_of_le_of_ne (le_pointOrder.mpr (a.bound hu)) (Ne.symm (hx u hu))))

theorem order_unique (a : HasOrder D n) (b : HasOrder D m) : n = m := by
  apply le_antisymm
  · exact le_of_not_gt fun h => b.sharp (a.bound.trans (Ideal.pow_le_pow_right h))
  · exact le_of_not_gt fun h => a.sharp (b.bound.trans (Ideal.pow_le_pow_right h))

theorem order_mul (h : IsComplexManifold R) (a : HasOrder D n) (b : HasOrder P m) :
    HasOrder (D * P) (n+m) := by
  refine ⟨by rw [pow_add]; exact mul_le_mul' a.bound b.bound,?_⟩
  obtain ⟨u,hu,e⟩ := achieves a
  obtain ⟨v,hv,g⟩ := achieves b
  intro f
  have w := next_iff.mp (le_pointOrder.mpr (f (Ideal.mul_mem_mul hu hv)))
  rw [pointOrder_mul h,e,g,Nat.cast_add] at w
  exact lt_irrefl _ w

theorem order_pow (h : IsComplexManifold R) (a : HasOrder D n) (d : ℕ) :
    HasOrder (D ^ d) (n*d) := by
  refine ⟨by rw [pow_mul]; exact Ideal.pow_right_mono a.bound _,?_⟩
  obtain ⟨u,hu,e⟩ := achieves a
  intro f
  have w := next_iff.mp (le_pointOrder.mpr (f (Ideal.pow_mem_pow hu _)))
  rw [pointOrder_pow h,e,nsmul_eq_mul,Nat.cast_mul,mul_comm (d : ℕ∞)] at w
  exact lt_irrefl _ w

theorem order_of_factors (h : IsComplexManifold R) (r : Factors I J d F)
    (a : HasOrder (J.atPoint x) n) (b : HasOrder (F.atPoint x) m) :
    HasOrder (I.atPoint x) (n*d+m) := by
  rw [r x]
  exact order_mul h (order_pow h a _) b

theorem order_total (h : IsComplexManifold T) (g : Stage π Z)
    (a : AlongCenter A.ideal Z d) (b : HasOrder ((A.up g a).atPoint y) m)
    (e : HasOrder ((exceptional π Z).atPoint y) 1) :
    HasOrder ((A.pull π).atPoint y) (d+m) := by
  rw [FiniteIdeal.total g a]
  have w := order_pow h e d
  rw [one_mul] at w
  exact order_mul h w b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
