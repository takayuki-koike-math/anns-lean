module

public import ANNS.ChapterIII.SurfaceNormalResult

/-! # ANNS III.2.71–72. The Jacobian ideal of one local equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}

/-- A complex-linear derivation, using the specified structure homomorphism.
This allows us to work with the canonical stalk rings directly. -/
structure FieldDer (α : ℂ →+* A) where
  op : A →+ A
  leibniz : ∀ a b, op (a*b) = a * op b + b * op a
  constant : ∀ c : ℂ, op (α c) = 0

instance : CoeFun (FieldDer α) (fun _ => A → A) := ⟨fun d => d.op⟩

namespace FieldDer

variable (d : FieldDer α)

theorem add (a b : A) : d (a+b) = d a + d b := map_add d.op _ _
theorem mul (a b : A) : d (a*b) = a * d b + b * d a := d.leibniz _ _
theorem one : d 1 = 0 := by simpa using d.constant 1
theorem zero : d 0 = 0 := map_zero d.op

theorem pow (x : A) (n : ℕ) : d (x ^ (n+1)) = (n+1 : ℕ) * (x ^ n * d x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1),d.mul,ih]
    push_cast
    ring

end FieldDer

/-- Include the equation itself, so that the ideal only depends on its
principal ideal, even after a change of defining function. -/
def jac (α : ℂ →+* A) (a : A) : Ideal A :=
  Ideal.span {a} ⊔ Ideal.span (range (fun d : FieldDer α => d a))

theorem equation (α : ℂ →+* A) (a : A) : a ∈ jac α a :=
  Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

theorem differential (d : FieldDer α) (a : A) : d a ∈ jac α a :=
  Ideal.mem_sup_right (Ideal.subset_span (mem_range_self d))

theorem jac_le {J : Ideal A} (h : a ∈ J) (hd : ∀ d : FieldDer α, d a ∈ J) :
    jac α a ≤ J := by
  apply sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  apply Ideal.span_le.mpr
  rintro _ ⟨d,rfl⟩
  exact hd d

theorem jac_mono (h : a ∣ b) : jac α b ≤ jac α a := by
  obtain ⟨u,rfl⟩ := h
  apply jac_le ((jac α a).mul_mem_right _ (equation α a))
  intro d
  rw [d.mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (equation α a))
    (Ideal.mul_mem_left _ _ (differential d a))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
