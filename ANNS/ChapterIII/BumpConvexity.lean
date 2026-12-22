module

public import ANNS.ChapterIII.BumpPeak

/-! # ANNS III.2.181 and 157. Convexity, a compact exceptional locus, and Steinness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
open Metric
variable {F : ℕ → X → ℂ} {k : ℕ}
variable {P : ℕ → Opens X} {B : ℕ → Set X}
open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
open Plurisubharmonic.Space
variable {v₀ : X → ℝ} {c b : ℝ}
open Oka.Grauert.Leray
variable {Y : Functions X}

theorem convex_of_levels (d : Continuous v₀) (e : Exhausts v₀)
    (m : ∀ b ≥ c, Approximates A (sublevel d b) ⊤) : Oka.Grauert.Convexity.Convex A := by
  intro K k
  obtain ⟨b,t⟩ := (k.image d).bddAbove
  have v := m (max c b + 1) ((le_max_left _ _).trans (lt_add_one _).le)
  have i : K ⊆ sublevel d (max c b + 1) := fun x hx =>
    lt_of_le_of_lt ((t (mem_image_of_mem v₀ hx)).trans (le_max_right _ _)) (lt_add_one _)
  exact (e _).of_isClosed_subset (A.hull_closed K) ((v.hull k i).trans subset_closure)

theorem exterior_bound (m : Approximates A U ⊤) : exceptionalSet A ⊆ U := by
  rintro x ⟨y,r,g⟩
  by_contra h
  obtain ⟨s,t⟩ := m.separates h r.symm
  exact t (g s).symm

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (p : Atlas A)
include p

theorem one_of_levels (d : Continuous v₀) (e : Exhausts v₀)
    (m : ∀ b ≥ c, Approximates A (sublevel d b) ⊤) : OneConvex A := by
  have h := convex_of_levels d e m
  exact (Oka.Grauert.Leray.compact_iff p).mpr
    ⟨h,(e c).of_isClosed_subset (exceptional_analytic p h).closed
      ((exterior_bound (m c le_rfl)).trans subset_closure)⟩

/-- A strongly 1-complete manifold has no exceptional core. -/
theorem stein_of_levels (d : Continuous v₀) (e : Exhausts v₀)
    (m : ∀ b, Approximates A (sublevel d b) ⊤) : IsStein A := by
  refine (stein_iff p).mpr
    ⟨convex_of_levels (c := 0) d e (fun b _ => m b),?_⟩
  intro x y i
  exact (m (v₀ x)).separates (show x ∉ sublevel d (v₀ x) from lt_irrefl (v₀ x)) i

end ANNS.ChapterIII.Bumping.Runge

