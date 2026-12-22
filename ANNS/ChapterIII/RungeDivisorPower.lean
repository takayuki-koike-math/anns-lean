module

public import ANNS.ChapterIII.RungeOutsideEquation

/-! # ANNS III.2.179. Positive powers of a Cartier divisor have the same punctured complement -/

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

theorem power_weil (h : IsComplexManifold R) (J : Cartier.Divisor R) (m : ℕ) :
    toWeil h (J^m) = m • toWeil h J :=
  congrArg Multiplicative.toAdd (map_pow (weilEquiv h) J m)

theorem support_multiple (L : Weil.Divisor R) {m : ℕ} (hm : 0 < m) :
    Weil.support (m • L) = Weil.support L := by
  ext x
  unfold Weil.support
  apply exists_congr
  intro Q
  have he : (m • L).val Q = (m:ℤ) * L.val Q := by
    rw [← nsmul_eq_mul]
    rfl
  simp [he,hm.ne']

theorem power_effective (h : Effective J) (m : ℕ) : Effective (J^m) :=
  allows_one.mp (allows_power h m)

theorem power_locus [T2Space X] [SecondCountableTopology X] {m : ℕ} (hm : 0 < m)
    (x : X) :
    x ∈ outside A (toWeil A.manifold P) ↔
      ev _ x (sectionD (P^m) (power_effective hP m)) ≠ 0 := by
  rw [Ne,DivisorMetric.support,power_weil,support_multiple _ hm]
  rfl

theorem power_pic (J : Cartier.Divisor R) (m : ℕ) :
    Twist.pic (J^m) = m • Twist.pic J := by
  induction m with
  | zero =>
    rw [pow_zero,zero_smul]
    exact add_right_cancel ((pic_mul 1 J).symm.trans (by rw [one_mul,zero_add]))
  | succ m ih => rw [pow_succ,pic_mul,ih,add_smul,one_smul]

end ANNS.ChapterIII.CurveRunge
