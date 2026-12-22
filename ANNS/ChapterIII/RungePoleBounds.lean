module

public import ANNS.ChapterIII.DivisorBundleRead
public import ANNS.ChapterIII.RungeAffineRatios

/-! # ANNS III.2.179. Addition and multiplication of globally bounded pole orders -/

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

theorem local_unit (D : Cartier.Divisor R) (x : R.space) :
    ∃ u : (Q R x)ˣ, cl _ u = Cartier.value R x D := by
  obtain ⟨V,hx,f,hf⟩ := local_equation D x
  exact ⟨atUnit R ⟨x,hx⟩ f,defines_iff.mp hf ⟨x,hx⟩⟩

theorem allows_product {s t : M R W} (h : Allows J s) (k : Allows D t) :
    Allows (J*D) (s*t) := by
  intro x u hu
  obtain ⟨v,hv⟩ := local_unit J x.val
  obtain ⟨w,hw⟩ := local_unit D x.val
  obtain ⟨a,ha⟩ := h x v hv
  obtain ⟨b,hb⟩ := k x w hw
  apply local_test (v:=v*w)
  · rw [hu,map_mul,map_mul,hv,hw]
  refine ⟨a*b,?_⟩
  rw [map_mul,ha,hb,map_mul,Units.val_mul]
  ring

theorem allows_power_zero (J : Cartier.Divisor R) :
    Allows (J^0) (1 : M R ⊤) := by
  intro x u hu
  rw [pow_zero,map_one] at hu
  apply local_test (v:=1) (by rw [hu,map_one])
  exact ⟨1,by simp⟩

theorem allows_power (hJ : Effective J) (m : ℕ) :
    Allows (J^m) (1 : M R ⊤) := by
  induction m with
  | zero => exact allows_power_zero J
  | succ m ih =>
    rw [pow_succ]
    simpa only [one_mul] using allows_product ih (allows_one.mpr hJ)

theorem allows_larger (hJ : Effective J) {m n : ℕ} (i : m ≤ n)
    {s : M R ⊤} (hs : Allows (J^m) s) : Allows (J^n) s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le i
  rw [pow_add]
  simpa only [mul_one] using allows_product hs (allows_power hJ l)

end ANNS.ChapterIII.CurveRunge
