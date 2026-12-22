module

public import ANNSUedaBridge.FormalDensity

/-! # ANNS IV.3.4. Finite coefficient blocks and their projective limit. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

/-- A fiber jet of order μ retains precisely u⁰,...,u^⌊μ/m⌋. -/
abbrev Block (m μ : ℕ) := Fin (μ / m + 1) → ℂ

def trim (m μ : ℕ) : (ℕ → ℂ) →L[ℂ] Block m μ :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val

include hm in
theorem retained (μ n : ℕ) : n < μ / m + 1 ↔ m*n ≤ μ := by
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le hm,Nat.mul_comm]

def realize (μ : ℕ) (v : Block m μ) : O hm :=
  partialSum hm (fun n => if h : n < μ/m + 1 then v ⟨n,h⟩ else 0) (μ/m+1)

theorem realizes (μ : ℕ) (v : Block m μ) :
    trim m μ (formal hm (realize hm μ v)) = v := by
  funext i
  unfold realize
  exact (partialSum_apply hm _ _ i.val i.isLt).trans (dite_eq_left i.isLt)

def compatible (m : ℕ) (v : ∀ μ,Block m μ) : Prop :=
  ∀ {μ ν},μ ≤ ν → ∀ (k : ℕ) (a : k < μ / m + 1) (b : k < ν / m + 1),
    v μ ⟨k,a⟩ = v ν ⟨k,b⟩

include hm in
theorem projective (v : ∀ μ,Block m μ) (hv : compatible m v) :
    ∃! f : ℕ → ℂ,∀ μ,trim m μ f = v μ := by
  have e (k : ℕ) := (retained hm (m*k) k).mpr le_rfl
  let f : ℕ → ℂ := fun k => v (m*k) ⟨k,e k⟩
  refine ⟨f,fun μ => funext fun i => hv ((retained hm μ i.val).mp i.isLt)
    i.val (e i.val) i.isLt,?_⟩
  intro y hy
  exact funext fun k => congrFun (hy (m*k)) ⟨k,e k⟩

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
