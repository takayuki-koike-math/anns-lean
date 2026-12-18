module

public import ANNS.ChapterIII.JensenScalar
public import ANNS.ChapterIII.PshAtlas

/-! # ANNS III.2.85. Convex nondecreasing substitutions in charts, including the scalar limit at a pole. -/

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

variable {ι : Type} [Fintype ι] {χ : (ι → ℝ) → ℝ} {G : ι → X → WithBot ℝ}

theorem psh_convex (ho : IsOpen U) (hg : ∀ i,A.PshOn (G i) U)
    (hc : ConvexOn ℝ univ χ) (hm : Monotone χ) :
    A.PshOn (Jensen.compose χ G) U := by
  intro x hx
  refine ⟨_,open_coords _ ho,mem_coords (A.mem x) hx,?_⟩
  exact Jensen.extended (F := fun i ↦ G i ∘ (A.chart x).e.symm) (open_coords _ ho)
    (fun i ↦ psh_coords (A.admits_chart x) (hg i)) hc hm

theorem psh_convex_real {g : ι → X → ℝ} (ho : IsOpen U)
    (hg : ∀ i,A.PshOn (Plane.ofReal (g i)) U)
    (hc : ConvexOn ℝ univ χ) (hm : Monotone χ) :
    A.PshOn (Plane.ofReal (fun x ↦ χ (fun i ↦ g i x))) U := by
  intro x hx
  refine ⟨_,open_coords _ ho,mem_coords (A.mem x) hx,?_⟩
  exact Jensen.real_comp (g := fun i ↦ g i ∘ (A.chart x).e.symm) (open_coords _ ho)
    (fun i ↦ psh_coords (A.admits_chart x) (hg i)) hc hm

theorem PshOn.convex_scalar {q : ℝ → ℝ} (h : A.PshOn u U) (ho : IsOpen U)
    (hc : ConvexOn ℝ univ q) (hm : Monotone q) :
    A.PshOn (Jensen.extend q ∘ u) U :=
  fun x hx ↦ ⟨_,open_coords _ ho,mem_coords (A.mem x) hx,Jensen.scalar (open_coords _ ho)
    (psh_coords (A.admits_chart x) h) hc hm⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
