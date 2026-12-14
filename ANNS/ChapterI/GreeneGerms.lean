module

public import ANNS.ChapterI.GreeneAtlas
public import ANNS.ChapterI.GreeneDiscs

/-! # The scalar approximation condition used in I.8.66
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

namespace EllipticKernel
variable (P : EllipticKernel H n m)

/-- An ordinary chart solution on an open set. -/
def SolvesOn (a : M) (V : Set (Chart n)) (u : Chart n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u V ∧ ∀ b,EqOn (runSystem (P.op a) (fun _ y ↦ (u y : ℂ)) b) 0 V

/-- The local consequence needed from Greene–Wu §1. Only one nonzero differential
per tangent direction is needed. -/
def LocalDirections : Prop :=
  ∀ a : M,∀ x ∈ (chartAt (Chart n) a).target,∀ v : Chart n,v ≠ 0 →
    ∃ V : Set (Chart n),IsOpen V ∧ x ∈ V ∧ V ⊆ (chartAt (Chart n) a).target ∧
      ∃ u : Chart n → ℝ,P.SolvesOn a V u ∧ fderiv ℝ u x v ≠ 0

/-- Data used on compact sets are locally constant or given by a local solution
in one of the charts. No extension outside the compact neighbourhood is required. -/
def Germ (g : M → ℝ) (x : M) : Prop :=
  (∃ c : ℝ,∀ᶠ y in 𝓝 x,g y = c) ∨ ∃ a : M, x ∈ (chartAt (Chart n) a).source ∧
    ∃ V : Set (Chart n),IsOpen V ∧ chartAt (Chart n) a x ∈ V ∧
      V ⊆ (chartAt (Chart n) a).target ∧ ∃ u : Chart n → ℝ,
        P.SolvesOn a V u ∧ ∀ y ∈ V,g ((chartAt (Chart n) a).symm y) = u y

/-- The compact C⁰ approximation theorem used by ANNS [GW], Lemma 2, restricted
to the above germs. This is a hypothesis of the general reduction. -/
def Runge : Prop :=
  ∀ L : Set M,IsCompact L → NoHoles L → ∀ g : M → ℝ,(∀ x ∈ L,P.Germ g x) →
    ∀ ε : ℝ,0 < ε → ∃ f : H,∀ x ∈ L,|f.val x - g x| < ε

variable {P} [T2Space M]

theorem Runge.two_constants [NormalSpace M] (hr : P.Runge) {L D : Set M}
    (hl : IsCompact L) (hd : IsCompact D) (hs : Disjoint L D)
    (hh : NoHoles (L ∪ D)) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : H,(∀ x ∈ L,|f.val x| < ε) ∧ ∀ x ∈ D,1 ≤ f.val x := by
  obtain ⟨U,V,hu,hv,hl',hd',hdj⟩ := normal_separation hl.isClosed hd.isClosed hs
  let g := U.indicator (fun _ ↦ (0 : ℝ)) + V.indicator (fun _ ↦ (2 : ℝ))
  have h₀ (x) (hx : x ∈ U) : g x = 0 := by
    simp [g,indicator_of_notMem (disjoint_left.mp hdj hx)]
  have h₂ (x) (hx : x ∈ V) : g x = 2 := by simp [g,hx]
  have hg : ∀ x ∈ L ∪ D,P.Germ g x := by
    rintro x (hx|hx)
    · exact Or.inl ⟨0,Filter.mem_of_superset (hu.mem_nhds (hl' hx)) h₀⟩
    · exact Or.inl ⟨2,Filter.mem_of_superset (hv.mem_nhds (hd' hx)) h₂⟩
  obtain ⟨f,hf⟩ := hr _ (hl.union hd) hh g hg (min ε 1) (lt_min hε one_pos)
  refine ⟨f,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · simpa [h₀ x (hl' hx)] using (lt_min_iff.mp (hf x (Or.inl hx))).1
  · have h := (abs_lt.mp (lt_min_iff.mp (hf x (Or.inr hx))).2).1
    rw [h₂ x (hd' hx)] at h
    linarith

end EllipticKernel

end ANNS.GreeneWu
