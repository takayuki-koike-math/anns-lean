module

public import ANNS.ChapterII.FramePullbackPicard
public import ANNS.ChapterII.FlatChernPower

/-! # ANNS II.3.99, II.3.103–104. Torsion in the Picard group and actual sheafified tensor powers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FramePullback

open Modules Descent Descent.Frame RankDescent PullbackStalk Twist.LocalCoordinates
open scoped TensorProduct Classical
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N : Modules.Mod Y} {U V T D : Opens Y} {W : Opens X} {r s : ℕ}
    {I : Type u} [Fintype I]

open InternalHom (scalars)
open Framing (invertible_tensor remark_3_104_tensor)

def power (M : Modules.Mod Y) : ℕ → Modules.Mod Y
  | 0 => scalars Y
  | n+1 => (Modules.tensor M).obj (power M n)

theorem power_invertible (h : Modules.Invertible M) (n : ℕ) :
    Modules.Invertible (power M n) := by
  induction n with
  | zero => exact unit_invertible Y
  | succ n ih => exact invertible_tensor ih h

theorem power_class (h : Modules.Invertible M) (n : ℕ) :
    lineClass (power M n) (power_invertible h n) = n • lineClass M h := by
  induction n with
  | zero => rw [zero_smul]; exact unit_class Y
  | succ n ih =>
    rw [succ_nsmul,← ih]
    exact remark_3_104_tensor (power_invertible h n) h

theorem power_trivial (h : Modules.Invertible M) (n : ℕ) :
    Nonempty (power M n ≅ scalars Y) ↔ n • lineClass M h = 0 := by
  rw [← class_eq_iff (power_invertible h n) (unit_invertible Y),unit_class,power_class]

theorem torsion_iff (h : Modules.Invertible M) :
    lineClass M h ∈ Submodule.torsion ℤ (Pic Y) ↔
      ∃ n : ℕ, 0 < n ∧ Nonempty (power M n ≅ scalars Y) := by
  simp only [ContinuousAtlas.torsion_iff_finite_order,power_trivial h]

theorem power_pullback (h : Modules.Invertible M) (n : ℕ) :
    Nonempty ((inverse f).obj (power M n) ≅ power ((inverse f).obj M) n) := by
  rw [← class_eq_iff (invertible f (power_invertible h n)) (power_invertible (invertible f h) n),
    ← picMap_apply f (power_invertible h n),power_class h,power_class (invertible f h),
    map_nsmul,picMap_apply f h]

theorem torsion_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : A) : e p ∈ Submodule.torsion ℤ B ↔ p ∈ Submodule.torsion ℤ A := by
  simp only [ContinuousAtlas.torsion_iff_finite_order,← map_nsmul,AddEquiv.map_eq_zero_iff]

end ANNS.ChapterII.Ringed.FramePullback
