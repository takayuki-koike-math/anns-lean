module

public import ANNS.ChapterIII.CurveOrders
public import ANNS.ChapterIII.DivisorCanonical

/-! # ANNS Exercise III.2 and (220). A meromorphic section with poles confined to one prescribed point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Weil Principal
open Fractions

theorem sigma_ne (x : R.space) (D : Cartier.Divisor R) :
    Cartier.Twist.sigma D ≠ 0 := by
  intro he
  have he' : (1 : Sections R.space ⊤) = 0 :=
    incl_injective R ⊤ (by rw [map_one,map_zero]; exact he)
  have h := congrArg (R.value (U:=⊤) ⟨x,trivial⟩) he'
  exact one_ne_zero (by simpa only [map_one,map_zero] using h : (1:ℂ) = 0)

theorem point_multiple (P : Component R) (n : ℕ) :
    Weil.Effective (n • single P) := by
  intro Q
  change 0 ≤ n • ((single P).val Q)
  rw [single_apply,nsmul_eq_mul]
  split <;> simp


variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

open Principal
variable [CompactSpace X]

variable [ConnectedSpace X]

include b in
theorem one_pole (p : X) (L : Picard.Classes A.object) :
    ∃ (E : Weil.Divisor A.object) (n : ℕ), 0 < n ∧ Weil.Effective E ∧
      lineOf A.manifold (E - n • single (point A.manifold (A.pure_iff.mpr b) p)) = L := by
  let n := (index A.object L).natAbs + 1
  let D := n • single (point A.manifold (A.pure_iff.mpr b) p)
  let _ := carrierCompact A
  have hp : 0 < index A.object (L + lineOf A.manifold D) := by
    rw [increment_all (increments b),show mass A.object D = n by
      unfold D
      rw [map_nsmul,mass_single,nsmul_eq_mul,mul_one]]
    unfold n
    omega
  obtain ⟨E,hE,e⟩ := effective_of_positive b _ hp
  exact ⟨E,n,Nat.succ_pos _,hE,by rw [map_sub,e];exact add_sub_cancel_right ..⟩

include b in
theorem exercise_III_2_ii (p : X) {M : Mod A.object} (m : Modules.Invertible M) :
    ∃ E F : Weil.Divisor A.object, Weil.Effective E ∧ Weil.Effective F ∧
      Weil.support F ⊆ {p} ∧
      Nonempty (M ≅ Cartier.Twist.sheaf (Cartier.ofWeil A.manifold (E-F))) ∧
      Cartier.Twist.sigma (Cartier.ofWeil A.manifold (E-F)) ≠ 0 := by
  obtain ⟨E,n,_,hE,he⟩ := one_pole b p (lineClass M m)
  let P := point A.manifold (A.pure_iff.mpr b) p
  refine ⟨E,n • single P,hE,point_multiple P n,?_,
    (class_eq_iff m (Cartier.Twist.rank _)).mp he.symm,sigma_ne (R:=A.object) p _⟩
  rintro x ⟨Q,hQ,hx⟩
  have heq : Q = P := by
    by_contra hn
    apply hQ
    change n • (single P).val Q = 0
    rw [single_apply,ite_eq_right hn,smul_zero]
  rw [heq] at hx
  exact hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex