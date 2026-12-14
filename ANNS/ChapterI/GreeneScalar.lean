module

public import ANNS.ChapterI.GreeneReduction

/-! # I.8.66 — canonical solution space from scalar differential expressions alone
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

variable [ChartedSpace (Chart n) M]

structure ScalarEquation (M : Type*) [TopologicalSpace M] (n m : ℕ) [ChartedSpace (Chart n) M] where
  op : M → Coefficients n 1 m
  smooth (a : M) : SmoothCoefficients (chartAt (Chart n) a).target (op a)
  elliptic (a : M) : ∀ x ∈ (chartAt (Chart n) a).target,EllipticAt (op a) x

namespace ScalarEquation
variable (P : ScalarEquation M n m)

def localFunction (a : M) (f : C(M,ℝ)) (y : Chart n) : ℂ :=
  (f ((chartAt (Chart n) a).symm y) : ℂ)

theorem integrable (a : M) (f : C(M,ℝ)) (hl : K ⊆ (chartAt (Chart n) a).target) (hc : IsCompact K)
    {ψ : Fin 1 → Chart n → ℂ} (hf : ∀ b,ContDiff ℝ ∞ (ψ b)) (hs : ∀ b,tsupport (ψ b) ⊆ K) :
    Integrable (fun y ↦ localFunction a f y * transposeSystem (P.op a) ψ 0 y) volume :=
  test_integrable (chartAt (Chart n) a).open_target hc hl (chartAt (Chart n) a).continuousOn_symm
    (smooth_transpose_test (chartAt (Chart n) a).open_target (P.smooth a) hl hc hf hs 0).continuous
    (transpose_support (P.op a) hc.isClosed hs 0) f

def solutions : Submodule ℝ C(M,ℝ) where
  carrier := {f | ∀ a,Weak (chartAt (Chart n) a).target (P.op a) (localFunction a f)}
  zero_mem' := by
    intro a K hl hc ψ hf hs
    simp [densityPair,localFunction]
  add_mem' := by
    intro f g hf hg a K hl hc ψ ht hs
    have hi := P.integrable a f hl hc ht hs
    have hj := P.integrable a g hl hc ht hs
    have he : localFunction (n := n) a (f+g) = localFunction a f + localFunction a g := by
      ext y
      simp [localFunction]
    rw [he]
    unfold densityPair
    simp only [Pi.add_apply,add_mul,integral_add hi hj]
    exact (congrArg₂ (· + ·) (hf a K hl hc ψ ht hs) (hg a K hl hc ψ ht hs)).trans (add_zero _)
  smul_mem' := by
    intro c f hf a K hl hc ψ ht hs
    have he : localFunction (n := n) a (c • f) = (c : ℂ) • localFunction a f := by
      ext y
      simp [localFunction]
    rw [he]
    unfold densityPair
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
    exact (congrArg ((c : ℂ) * ·) (hf a K hl hc ψ ht hs)).trans (mul_zero _)

def kernel : EllipticKernel P.solutions n m where
  op := P.op
  smooth := P.smooth
  elliptic := P.elliptic
  criterion f := forall_congr' fun a ↦ (solves_iff (chartAt (Chart n) a).open_target
    (P.smooth a) (P.elliptic a) (chartAt (Chart n) a).continuousOn_symm f).symm

end ScalarEquation

end ANNS.GreeneWu
