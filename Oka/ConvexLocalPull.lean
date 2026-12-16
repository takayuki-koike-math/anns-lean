module

public import Oka.ConvexLocalExistence

/-! Sections on the local Stein space and on saturated open sets represent the same functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Model
open Stein.Open
variable (M : Model A U)

def trace (K : Set X) : Set M.Y := M.j '' (Subtype.val ⁻¹' K)

def back (D : Opens M.Y) : Opens X := up U (pre M.j D)

theorem back_le (D : Opens M.Y) : M.back D ≤ U := up_le _

theorem back_iff {D : Opens M.Y} (y : U) :
    y.val ∈ M.back D ↔ M.j y ∈ D := up_mem U y

theorem back_mono {D E : Opens M.Y} (i : D ≤ E) : M.back D ≤ M.back E :=
  up_mono U (pre_le M.j i)

theorem lift {D : Opens M.Y} {t : X → ℂ} (h : Hol A (M.back D) t) :
    ∃ s : Coeff M.B.R D, ∀ (y : U) (hy : M.j y ∈ D), t y.val = M.B.ev ⟨M.j y,hy⟩ s := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨s,hs⟩ := M.full.lift D u
  exact ⟨s,fun y hy => (hu ⟨y.val,(M.back_iff y).mpr hy⟩).symm.trans (hs ⟨y,hy⟩)⟩

theorem lift_all {t : X → ℂ} (h : Hol A U t) :
    ∃ s : M.B.Global, ∀ y : U, t y.val = M.B.val s (M.j y) := by
  obtain ⟨s,hs⟩ := M.lift (h.mono (M.back_le ⊤))
  exact ⟨s,fun y => hs y trivial⟩

theorem pullback {D : Opens M.Y} (s : Coeff M.B.R D) {t : X → ℂ}
    (e : ∀ (y : U) (hy : M.j y ∈ D), t y.val = M.B.ev ⟨M.j y,hy⟩ s) :
    Hol A (M.back D) t := by
  refine ⟨pull M.map.ringMap D s,?_⟩
  rintro ⟨_,y,hy,rfl⟩
  exact (M.map.ev s ⟨y,hy⟩).trans (e y hy).symm

theorem pull_all (s : M.B.Global) {t : X → ℂ}
    (e : ∀ y : U, t y.val = M.B.val s (M.j y)) : Hol A U t := by
  have k : U ≤ M.back ⊤ := fun x hx => (M.back_iff ⟨x,hx⟩).mpr trivial
  exact (M.pullback s (fun y _ => e y)).mono k

theorem lifts_global (s : A.Global) :
    ∃ t : M.B.Global, ∀ y : U, A.val s y.val = M.B.val t (M.j y) :=
  M.lift_all ((hol_global s).mono le_top)

theorem hull_trace {y : U} (hy : M.j y ∈ M.B.hull (M.trace K)) : y.val ∈ A.hull K := by
  intro t r h
  obtain ⟨b,hb⟩ := M.lifts_global t
  rw [hb]
  apply hy b r
  rintro _ ⟨z,hz,rfl⟩
  rw [← hb]
  exact h z.val hz

end Model
end Oka.Grauert.Convexity
