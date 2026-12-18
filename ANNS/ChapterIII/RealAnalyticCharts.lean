module

public import ANNS.ChapterIII.RealZeroEquation
public import ANNS.ChapterIII.ComplexSecondCoherence
public import ANNS.ChapterIII.PatchTransition

/-! # ANNS III.2.55. The real-analytic hypotheses of Łojasiewicz's triangulation theorem -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace Underlying

variable {X : Type} [TopologicalSpace X] (C : X → Chart X)

def RealAtlas (n : ℕ) : Prop :=
  (∀ x, (C x).dim = n) ∧ (∀ x, x ∈ (C x).e.source) ∧
    ∀ (x y z : X), z ∈ (C x).e.source → z ∈ (C y).e.source →
      AnalyticAt ℝ (Chart.coord (C x) (C y) id) ((C x).e z)

def RealZero (S : Set X) : Prop :=
  ∀ x, ∃ F : H (C x).dim → ℝ, AnalyticAt ℝ F ((C x).e x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ F ((C x).e y) = 0

theorem forget (a : Atlas X) (h : ∀ x, (a.chart x).dim = n) : RealAtlas a.chart n :=
  ⟨h,a.mem,fun x y _ hx hy ↦ (a.transition x y hx hy).2.restrictScalars⟩

variable (a : ∀ x : R.space, Patch R x)

theorem real_zero (ha : AnalyticSubset R A) : RealZero (induced a).chart A := by
  intro p
  obtain ⟨V,hp,r,s,he⟩ := ha p
  let u (i : Fin r) (x : R.space) := if h : x ∈ V then R.value (U := V) ⟨x,h⟩ (s i) else 0
  have hu (i : Fin r) : LocRingSpC.Represents (X := R) V (u i) :=
    ⟨s i,fun x ↦ by simp [u,x.property]⟩
  let b := (a p).toChart
  let g (i : Fin r) := u i ∘ b.e.symm
  have hg (i) : AnalyticAt ℂ (g i) (b.e p) := (a p).test (hu i) hp (a p).center_mem
  refine ⟨RealEquation.squares g, RealEquation.analytic hg, ?_⟩
  filter_upwards [V.isOpen.mem_nhds hp,b.e.open_source.mem_nhds (a p).center_mem]
    with y hy hby
  change y ∈ A ↔ RealEquation.squares g (b.e y) = 0
  rw [RealEquation.zero_iff]
  have hy' : y ∈ V := hy
  exact (he ⟨y,hy⟩).trans (forall_congr' fun i ↦ by simp [g,b.e.left_inv hby,u,hy'])

end Underlying

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
