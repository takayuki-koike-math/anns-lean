module

public import ANNS.ChapterIII.OhsawaRegularSum

/-! # ANNS III.2.192. A smooth signed summand with prescribed support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2440000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)

structure Part (A : Atlas X) (Ω : Opens X) (f : X → ℝ) : Prop where
  smooth : A.RealCOn ∞ f univ
  inside : ∀ y ∈ Ω, f y ≤ 0
  outside : ∀ y ∉ Ω, 0 ≤ f y
  edge : ∀ y ∈ ∂₀ Ω, f y = 0

def Active (A : Atlas X) (Ω : Opens X) (f : X → ℝ) (y : X) : Prop :=
  (y ∈ Ω → f y < 0) ∧ (y ∈ ∂₀ Ω → Signed A Ω f y)

def LocalSign (A : Atlas X) (Ω : Opens X) (ρ : X → ℝ) (y : X) : Prop :=
  A.RealCAt ∞ ρ y ∧ (y ∈ Ω ↔ ρ y < 0) ∧ (y ∈ ∂₀ Ω → Signed A Ω ρ y)

theorem SmoothBoundary.local_sign (h : SmoothBoundary A Ω)
    (m : x ∈ closure (Ω : Set X)) :
    ∃ ρ, ∀ᶠ y in 𝓝 x, LocalSign A Ω ρ y := by
  by_cases k : x ∈ Ω
  · refine ⟨fun _ => -1,?_⟩
    filter_upwards [Ω.isOpen.mem_nhds k] with y hy
    exact ⟨const_smooth A _ _ trivial,iff_of_true hy (by norm_num),fun u =>
      (u.2 (Ω.isOpen.interior_eq.symm ▸ hy)).elim⟩
  obtain ⟨ρ,u⟩ := h x ⟨m,by rwa [Ω.isOpen.interior_eq]⟩
  exact ⟨ρ,u.smooth.and (u.side.and u.near)⟩

theorem signed_product {U : Opens X} (l : ∀ y ∈ U, LocalSign A Ω ρ y)
    (d : A.RealCOn ∞ ψ univ) (k : ∀ y ∉ U, ∀ᶠ z in 𝓝 y, ψ z = 0)
    (p : ∀ y, 0 ≤ ψ y) :
    Part A Ω (ψ * ρ) ∧ ∀ y, 0 < ψ y → Active A Ω (ψ * ρ) y := by
  have t (y) (m : y ∉ U) : (ψ * ρ) =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [k y m] with z hz
    rw [Pi.mul_apply,hz,zero_mul]
  have a : A.RealCOn ∞ (ψ * ρ) univ := by
    intro y _
    by_cases m : y ∈ U
    · have b : ContDiffAt ℝ ∞ (ψ ∘ (A.chart y).e.symm) ((A.chart y).e y) := d _ trivial
      have c : ContDiffAt ℝ ∞ (ρ ∘ (A.chart y).e.symm) ((A.chart y).e y) := (l y m).1
      exact b.mul c
    exact (contDiffAt_const (𝕜:=ℝ) (n:=∞) (c:=(0:ℝ))).congr_of_eventuallyEq ((t y m).comp_tendsto
      ((A.chart y).e.tendsto_symm (A.mem y)))
  have e (y) (b : y ∈ ∂₀ Ω) : (ψ*ρ) y = 0 := by
    by_cases m : y ∈ U
    · rw [Pi.mul_apply,((l y m).2.2 b).value,mul_zero]
    exact (t y m).self_of_nhds
  refine ⟨⟨a,fun y b => ?_,fun y b => ?_,e⟩,fun y u => ?_⟩
  · by_cases m : y ∈ U
    · exact mul_nonpos_of_nonneg_of_nonpos (p y) ((l y m).2.1.mp b).le
    exact (t y m).self_of_nhds.le
  · by_cases m : y ∈ U
    · exact mul_nonneg (p y) (not_lt.mp (mt (l y m).2.1.mpr b))
    exact (t y m).self_of_nhds.ge
  have m : y ∈ U := by_contra fun o => u.ne ((k y o).self_of_nhds.symm)
  refine ⟨fun b => mul_neg_of_pos_of_neg u ((l y m).2.1.mp b),fun b => ?_⟩
  have h := (l y m).2.2 b
  have z := (real_cont d).continuousAt.eventually (lt_mem_nhds (half_lt_self u))
  refine h.of_bounded a (half_pos u) ?_ ?_ e
  · filter_upwards [z,h.side] with t ht i j
    exact mul_le_mul_of_nonpos_right ht.le (i.mp j).le
  filter_upwards [z,h.side] with t ht i j
  exact mul_le_mul_of_nonneg_right ht.le (not_lt.mp (mt i.mpr j))

end ANNS.ChapterIII.Ohsawa.Hartogs
