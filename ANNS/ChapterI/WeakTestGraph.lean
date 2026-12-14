module

public import ANNS.ChapterI.HilbertLaplacian
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # I.8.63. Minimal and distributional graphs from a test pair. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.GraphCore

open Filter Topology WithLp
open scoped InnerProductSpace ComplexConjugate
variable {V W H K : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Smooth compactly supported tests, their inclusions, a differential
and its formal adjoint. Neither maximal operator is supplied. -/
structure Pair (V W H K : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  j : V →ₗ[ℂ] H
  k : W →ₗ[ℂ] K
  a : V →ₗ[ℂ] W
  b : W →ₗ[ℂ] V
  ibp : ∀ x y,⟪k (a x),k y⟫_ℂ=⟪j x,j (b y)⟫_ℂ

namespace Pair
variable (P : Pair V W H K)
def dual : Pair W V K H where
  j := P.k
  k := P.j
  a := P.b
  b := P.a
  ibp x y := by rw [← inner_conj_symm,← P.ibp,inner_conj_symm]

def Weak (u : H) (v : K) : Prop := ∀ y,⟪P.k y,v⟫_ℂ=⟪P.j (P.b y),u⟫_ℂ

def testGraph : V →ₗ[ℂ] WithLp 2 (H × K) :=
  (prodContinuousLinearEquiv 2 ℂ H K).symm.toLinearEquiv.toLinearMap.comp (P.j.prod (P.k.comp P.a))

def minimal : Submodule ℂ (WithLp 2 (H × K)) := P.testGraph.range.topologicalClosure

theorem test_mem (x : V) : P.testGraph x ∈ P.minimal :=
  Submodule.le_topologicalClosure _ ⟨x,rfl⟩

theorem minimal_weak {z : WithLp 2 (H × K)} (hz : z ∈ P.minimal) :
    P.Weak z.ofLp.1 z.ofLp.2 := by
  intro y
  have h := (prodContinuousLinearEquiv 2 ℂ H K).continuous
  have h₁ : Continuous (fun z : WithLp 2 (H × K) ↦ ⟪P.k y,z.ofLp.2⟫_ℂ) :=
    continuous_const.inner h.snd
  have h₂ : Continuous (fun z : WithLp 2 (H × K) ↦ ⟪P.j (P.b y),z.ofLp.1⟫_ℂ) :=
    continuous_const.inner h.fst
  apply closure_minimal (s:=(P.testGraph.range : Set _)) _ (isClosed_eq h₁ h₂) hz
  rintro _ ⟨x,rfl⟩
  change ⟪P.k y,P.k (P.a x)⟫_ℂ=⟪P.j (P.b y),P.j x⟫_ℂ
  rw [← inner_conj_symm,P.ibp,inner_conj_symm]

theorem weak_unique (hd : DenseRange P.k) {u : H} {v w : K}
    (hv : P.Weak u v) (hw : P.Weak u w) : v=w := by
  have h : (fun a : K ↦ ⟪a,v⟫_ℂ)=(fun a : K ↦ ⟪a,w⟫_ℂ) :=
    hd.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (funext fun y ↦ (hv y).trans (hw y).symm)
  have he := congrFun h (v-w)
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [inner_sub_right,he,sub_self]

end Pair

end ANNS.GraphCore
