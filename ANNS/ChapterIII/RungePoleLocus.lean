module

public import ANNS.ChapterIII.RungeRestrictionMap
public import ANNS.ChapterIII.CurvePrimePoints

/-! # ANNS III.2.179. Compactness converts the pointwise pole condition into one uniform multiple -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

open CurveIndex

/-- The negative coefficients give the pole set, with no arbitrary cutoff. -/
def negativeSet (L : Weil.Divisor R) : Set R.space :=
  {x | ∃ Q : Weil.Component R,L.val Q < 0 ∧ x ∈ Q.val}

theorem negative_subset (h : IsComplexManifold R) (b : PureDim R 1)
    (L N : Weil.Divisor R) :
    negativeSet L ⊆ Weil.support N ↔
      ∀ Q : Weil.Component R,N.val Q = 0 → 0 ≤ L.val Q := by
  constructor
  · intro hs Q hq
    by_contra! hn
    obtain ⟨x,hx⟩ := Q.nonempty
    obtain ⟨Q',hn',hx'⟩ := hs (show x ∈ negativeSet L from ⟨Q,hn,hx⟩)
    have he : Q = Q' := (point_eq h b x Q hx).symm.trans (point_eq h b x Q' hx')
    exact hn' (he ▸ hq)
  rintro hi x ⟨Q,hq,hx⟩
  exact ⟨Q,fun he => (hi Q he).not_gt hq,hx⟩

theorem bounded_multiple [CompactSpace R.space] (L N : Weil.Divisor R)
    (hn : Weil.Effective N) :
    (∃ i : ℕ,Weil.Effective (L + i • N)) ↔
      ∀ Q : Weil.Component R,N.val Q = 0 → 0 ≤ L.val Q := by
  have eq (i : ℕ) (Q : Weil.Component R) :
      (L + i • N).val Q = L.val Q + (i:ℤ)*N.val Q := by
    rw [← nsmul_eq_mul]
    rfl
  constructor
  · rintro ⟨i,hi⟩ Q hq
    simpa only [eq,hq,mul_zero,add_zero] using hi Q
  intro hc
  let i := (points L).sup (fun P => (L.val P).natAbs)
  refine ⟨i,fun Q => ?_⟩
  rw [eq]
  by_cases hq : N.val Q = 0
  · simpa only [hq,mul_zero,add_zero] using hc Q hq
  have h1 : 1 ≤ N.val Q := by have := hn Q; omega
  have h2 : (L.val Q).natAbs ≤ i := by
    by_cases hz : L.val Q = 0
    · simp [hz]
    exact Finset.le_sup (f:=fun P => (L.val P).natAbs) ((mem_points L Q).mpr hz)
  have he := le_mul_of_one_le_right (Int.natCast_nonneg i) h1
  omega

end ANNS.ChapterIII.CurveRunge
