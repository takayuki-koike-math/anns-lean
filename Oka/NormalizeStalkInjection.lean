module

public import Oka.NormalizeLocalDominance
public import Oka.NormalizeNormalDomain
public import Oka.TraceTensorAction

/-! All local maps of a modification preserve non-zero-divisors and are injective over domain stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable (h : IsModification u)

namespace IsModification

include h

theorem along_nonzero (y : Fiber j p) {x : baseStalk A p}
    (hx : x ∈ nonZeroDivisors (baseStalk A p)) :
    TraceTensor.alongHom u.ringMap p y x ∈ nonZeroDivisors (baseStalk B y.val) := by
  obtain ⟨y,hy⟩ := y
  change j y = p at hy
  subst p
  exact h.pull_nonzero y hx

theorem stalk_injective (d : IsDomain (baseStalk A p)) (y : Fiber j p) :
    Function.Injective (TraceTensor.alongHom u.ringMap p y) := by
  have := StalkRing.nontrivial B.trivialThickening y.val
  intro x z e
  by_contra t
  have k := h.along_nonzero y (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr t))
  rw [map_sub,e,sub_self] at k
  exact one_ne_zero (mem_nonZeroDivisors_iff_right.mp k 1 (mul_zero _))

theorem injective_of_normal (n : NormalAt A p) (y : Fiber j p) :
    Function.Injective (TraceTensor.alongHom u.ringMap p y) :=
  h.stalk_injective (n.domain h.target) y

end IsModification
end Oka.Grauert.Normalize
