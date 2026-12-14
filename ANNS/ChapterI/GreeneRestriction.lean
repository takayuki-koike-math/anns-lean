module

public import ANNS.ChapterI.GreeneKernel
public import ANNS.ChapterI.GreeneSlope

/-! # Interior regularity of the compact-open closure of local restrictions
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

theorem Solves.restrict {Z : Type*} [TopologicalSpace Z] {V : Set (Chart n)}
    (ho : IsOpen V) (hv : V ⊆ U) {f : C(M,ℝ)} (hf : Solves A U φ f)
    {ψ : Chart n → Z} {g : C(Z,ℝ)} (he : ∀ x ∈ V,g (ψ x) = f (φ x)) : Solves A V ψ g := by
  refine ⟨(hf.1.mono hv).congr he,fun b y hy ↦ ?_⟩
  refine Eq.trans ?_ (hf.2 b (hv hy))
  have hc : EqOn (fun x ↦ (g (ψ x) : ℂ)) (fun x ↦ (f (φ x) : ℂ)) V :=
    fun x hx ↦ congrArg Complex.ofReal (he x hx)
  simp only [run_entries,systemEntry,fun w ↦ diff_congr ho hc w hy]

def restriction (H : Submodule ℝ C(M,ℝ)) {Z : Type*} [TopologicalSpace Z] (q : C(Z,M)) :
    H →ₗ[ℝ] C(Z,ℝ) := (ContinuousMap.compCLM ℝ ℝ q).toLinearMap.comp H.subtype

theorem closure_smooth {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] (q : C(Z,M)) {V : Set (Chart n)} {ψ : Chart n → Z}
    (ho : IsOpen V) (hv : V ⊆ U) (ha : SmoothCoefficients U A) (he : ∀ x ∈ U,EllipticAt A x)
    (h : ∀ f : H,Solves A U φ f.val) (hψ : ContinuousOn ψ V)
    (hq : ∀ x ∈ V,q (ψ x) = φ x) :
    ∀ f : (restriction H q).range.topologicalClosure,ContDiffOn ℝ ∞ (f.val ∘ ψ) V := by
  have hs : ((restriction H q).range : Set C(Z,ℝ)) ⊆ {g | Solves A V ψ g} := by
    rintro _ ⟨f,rfl⟩
    exact (h f).restrict ho hv (fun x hx ↦ congrArg f.val (hq x hx))
  have hv' := closed_solutions ho (A := A) (fun z a b ↦ (ha z a b).mono hv)
    (fun y hy ↦ he y (hv hy)) hψ
  exact fun f ↦ (show Solves A V ψ f.val from closure_minimal hs hv' f.property).1

end ANNS.GreeneWu
