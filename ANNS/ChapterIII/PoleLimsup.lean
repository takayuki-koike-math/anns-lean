module

public import ANNS.ChapterIII.RemovablePshAlgebra

/-! # ANNS III.2.94. The neighborhood limsup from the complement and its value at an ordinary point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

open Plurisubharmonic.Envelope

namespace Removal

variable {C b : ℝ}

def BoundedAboveNear (E : Set X) (u : X → WithBot ℝ) : Prop :=
  ∀ x ∈ E, ∃ C : ℝ, ∀ᶠ z in 𝓝[Eᶜ] x, u z ≤ C

def cut (E : Set X) (u : X → WithBot ℝ) (z : X) : WithBot ℝ :=
  if z ∈ E then ⊥ else u z

omit [TopologicalSpace X] in
theorem cut_in (hz : x ∈ E) : cut E u x = ⊥ := ite_eq_left hz

omit [TopologicalSpace X] in
theorem cut_out (hz : x ∉ E) : cut E u x = u x := ite_eq_right hz

def extension (E : Set X) (u : X → WithBot ℝ) (x : X) := limsup u (𝓝[Eᶜ] x)

theorem extension_reg (E : Set X) (u : X → WithBot ℝ) : extension E u = reg (cut E u) := by
  funext z
  change sInf {c | ∀ᶠ y in 𝓝[Eᶜ] z, u y ≤ c} = reg (cut E u) z
  rw [reg_eq]
  apply congrArg sInf
  ext c
  change (∀ᶠ y in 𝓝[Eᶜ] z, u y ≤ c) ↔ ∀ᶠ y in 𝓝 z, cut E u y ≤ c
  rw [eventually_nhdsWithin_iff]
  apply eventually_congr
  filter_upwards with y
  by_cases h : y ∈ E <;> simp [cut,h]

theorem bound_at (h : UpperSemicontinuousAt u x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, u y ≤ C := by
  obtain ⟨C,hc⟩ : ∃ C : ℝ, u x < C := by
    cases u x with
    | bot => exact ⟨0,WithBot.bot_lt_coe _⟩
    | coe a => exact ⟨a+1,WithBot.coe_lt_coe.mpr (by linarith)⟩
  exact ⟨C,(h _ hc).mono fun _ hy ↦ hy.le⟩

theorem outside (hc : IsClosed E) (hp : A.PshOn u Eᶜ) :
    EqOn (extension E u) u Eᶜ := by
  intro x hx
  have hu := (hp x hx).upper
  obtain ⟨C,hC⟩ := bound_at hu
  unfold extension
  rw [nhdsWithin_eq_nhds.mpr (hc.isOpen_compl.mem_nhds hx)]
  exact fixed ⟨C,hC⟩ hu

end Removal

end Atlas

end ANNS.ChapterIII.ComplexGeometry
