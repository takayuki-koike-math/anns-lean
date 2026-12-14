module

public import ANNS.ChapterI.CellPi
public import Mathlib.Topology.CompactOpen

/-! # The double mapping cylinder with the actual gluing topology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Cylinder

variable {A X D Y G : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace D] [TopologicalSpace Y] [Group G] {f : C(A,X)} {g : C(A,D)}

/-- Normal forms for the quotient of X ⊔ (A × I) ⊔ D by the two attaching maps. -/
inductive Space (f : C(A,X)) (g : C(A,D)) where
  | base (x : X)
  | tip (d : D)
  | band (a : A) (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1)

open Space

def ray (f : C(A,X)) (g : C(A,D)) (a : A) (t : I) : Space f g :=
  if h : t = 0 then base (f a) else if k : t = 1 then tip (g a) else band a t h k

@[simp] theorem ray_zero (a : A) : ray f g a 0 = base (f a) := by simp [ray]
@[simp] theorem ray_one (a : A) : ray f g a 1 = tip (g a) := by simp [ray]
theorem ray_band (a : A) (t : I) (h : t ≠ 0) (k : t ≠ 1) :
    ray f g a t = band a t h k := by simp [ray,h,k]

def bar (f : C(A,X)) (g : C(A,D)) (p : A × I) := ray f g p.1 p.2

instance topology : TopologicalSpace (Space f g) :=
  TopologicalSpace.coinduced base inferInstance ⊔
    TopologicalSpace.coinduced tip inferInstance ⊔ TopologicalSpace.coinduced (bar f g) inferInstance

theorem op {S : Set (Space f g)} : IsOpen S ↔
    (IsOpen (base ⁻¹' S) ∧ IsOpen (tip ⁻¹' S)) ∧ IsOpen (bar f g ⁻¹' S) := Iff.rfl

@[fun_prop] theorem continuous_base : Continuous (base (f := f) (g := g)) :=
  continuous_def.mpr fun _ h ↦ (op.mp h).1.1

@[fun_prop] theorem continuous_tip : Continuous (tip (f := f) (g := g)) :=
  continuous_def.mpr fun _ h ↦ (op.mp h).1.2

@[fun_prop] theorem continuous_bar : Continuous (bar f g) :=
  continuous_def.mpr fun _ h ↦ (op.mp h).2

@[fun_prop] theorem continuous_ray (a : A) : Continuous (ray f g a) :=
  continuous_bar.comp (continuous_const.prodMk continuous_id)

theorem desc {S : Set (Space f g)} (ho : IsOpen S) {F : Space f g → Y}
    (hl : ContinuousOn (F ∘ base) (base ⁻¹' S)) (hr : ContinuousOn (F ∘ tip) (tip ⁻¹' S))
    (hc : ContinuousOn (F ∘ bar f g) (bar f g ⁻¹' S)) : ContinuousOn F S := by
  apply (continuousOn_open_iff ho).mpr
  intro V hv
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := op.mp ho
  exact op.mpr ⟨⟨hl.isOpen_inter_preimage h₁ hv,hr.isOpen_inter_preimage h₂ hv⟩,
    hc.isOpen_inter_preimage h₃ hv⟩

def level : Space f g → I
  | base _ => 0
  | tip _ => 1
  | band _ t _ _ => t

@[simp] theorem level_ray (a : A) (t : I) : level (ray f g a t) = t := by
  unfold ray
  split_ifs <;> simp_all [level]

@[fun_prop] theorem continuous_level : Continuous (level (f := f) (g := g)) := by
  apply continuousOn_univ.mp
  apply desc isOpen_univ continuousOn_const continuousOn_const
  simp only [Function.comp_def,bar,level_ray]
  exact continuous_snd.continuousOn

def L (f : C(A,X)) (g : C(A,D)) := {z : Space f g | level z ≠ 1}
def R (f : C(A,X)) (g : C(A,D)) := {z : Space f g | level z ≠ 0}

theorem openL : IsOpen (L f g) := isOpen_ne_fun continuous_level continuous_const
theorem openR : IsOpen (R f g) := isOpen_ne_fun continuous_level continuous_const

theorem cover (z : Space f g) : z ∈ L f g ∨ z ∈ R f g :=
  by
    by_cases h : level z = 0
    · exact Or.inl (show level z ≠ 1 by rw [h];exact zero_ne_one)
    · exact Or.inr h

theorem rayL (a : A) (t : I) : ray f g a t ∈ L f g ↔ t ≠ 1 := by simp [L]
theorem rayR (a : A) (t : I) : ray f g a t ∈ R f g ↔ t ≠ 0 := by simp [R]

def edge (f : C(A,X)) (g : C(A,D)) (a : A) : Path (base (f a)) (tip (g a) : Space f g) where
  toFun := ray f g a
  continuous_toFun := continuous_ray a
  source' := ray_zero a
  target' := ray_one a


end Cylinder

end ANNS.AlgebraicTopology.Cell
