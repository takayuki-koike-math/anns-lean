module

public import ANNS.ChapterIII.LocalZeroColumn

/-! # ANNS III.2.19. Homogeneous forms of total degree k and the full signed rule. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

def totalDegree (U : Opens (H n)) (k : ℕ) : Submodule ℂ (Local U) :=
  Submodule.span ℂ {v | ∃ p q : ℕ, p+q = k ∧ v ∈ degree U p q}

theorem total_mem {v : Local U} (hv : v ∈ degree U p q) (e : p+q=k) :
    v ∈ totalDegree U k := Submodule.subset_span ⟨p,q,e,hv⟩

theorem front_add (a b : Local U) (u : Column U r) :
    front (a+b) u = front a u + front b u := funext fun _ ↦ add_mul _ _ _

theorem front_smul (c : ℂ) (a : Local U) (u : Column U r) :
    front (c • a) u = c • front a u := funext fun _ ↦ smul_mul_assoc _ _ _

theorem front_zero (u : Column U r) : front 0 u = 0 := funext fun _ ↦ zero_mul _

theorem total_graded {Γ : Square U r} (hΓ : IsOne Γ) {a : Local U}
    (ha : a ∈ totalDegree U k) (u : Column U r) :
    operate Γ (front a u) =
      front (d (direction U) a) u + ((-1:ℂ)^k) • front a (operate Γ u) := by
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,e,h⟩ := h
    rw [← e]
    exact graded hΓ h u
  | zero => simp only [front_zero,map_zero,smul_zero,add_zero]
  | add _ _ _ _ ha hb =>
    rw [front_add,map_add,ha,hb,map_add,front_add,front_add,smul_add,add_add_add_comm]
  | smul c v _ h =>
    rw [front_smul,map_smul,h,map_smul,front_smul,front_smul,smul_add,smul_comm c ((-1:ℂ)^k)]

theorem total_wedge {u v : Local U} (hu : u ∈ totalDegree U k)
    (hv : v ∈ totalDegree U l) : u * v ∈ totalDegree U (k+l) := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,hk,h⟩ := h
    induction hv using Submodule.span_induction with
    | mem _ g =>
      obtain ⟨r,s,hl,g⟩ := g
      exact total_mem (wedge_degree h g) (by omega)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
