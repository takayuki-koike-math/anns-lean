module

public import ANNSUedaBridge.AffineWindow

/-! # ANNS V.4.10. Smooth semipositive germs and strictness of a finite sum. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Plurisubharmonic Plurisubharmonic.Strict Calculus
open scoped ComplexOrder
variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y} {f g : Y → ℝ}

def read (B : Atlas Y) (f : Y → ℝ) (y : Y) :=
  matrix (f ∘ (B.chart y).e.symm) ((B.chart y).e y)

structure Mild (B : Atlas Y) (f : Y → ℝ) (y : Y) : Prop where
  smooth : ContDiffAt ℝ ∞ (f ∘ (B.chart y).e.symm) ((B.chart y).e y)
  positive : (read B f y).PosSemidef

theorem read_congr (e : f =ᶠ[𝓝 y] g) :
    read B f y = read B g y := by
  have h := (e.comp_tendsto ((B.chart y).e.tendsto_symm (B.mem y))).fun_comp Complex.ofReal
  apply Matrix.ext
  intro i j
  exact Levi.levi_congr h (OneOne.e i) (OneOne.e j)

theorem Mild.congr (h : Mild B f y) (e : f =ᶠ[𝓝 y] g) : Mild B g y := by
  refine ⟨?_,by rw [← read_congr e];exact h.positive⟩
  have hs : ContDiffAt ℝ ∞ (f ∘ (B.chart y).e.symm) ((B.chart y).e y) := h.smooth
  exact hs.congr_of_eventuallyEq (e.symm.comp_tendsto ((B.chart y).e.tendsto_symm (B.mem y)))

theorem Mild.c2 (h : Mild B f y) :
    ContDiffAt ℝ 2 (f ∘ (B.chart y).e.symm) ((B.chart y).e y) :=
  ContDiffAt.of_le h.smooth (by simp)

theorem Mild.strict (h : Mild B f y) :
    B.StrictPshAt (Plane.ofReal f) y ↔ (read B f y).PosDef :=
  strict_iff_at h.c2

theorem Mild.read_add (h : Mild B f y) (k : Mild B g y) :
    read B (f+g) y = read B f y + read B g y := matrix_add h.c2 k.c2

theorem Mild.add (h : Mild B f y) (k : Mild B g y) : Mild B (f+g) y :=
  ⟨h.smooth.add k.smooth,by rw [h.read_add k];exact h.positive.add k.positive⟩

theorem Mild.zero (B : Atlas Y) (y : Y) : Mild B 0 y := by
  refine ⟨contDiffAt_const (c := (0:ℝ)),?_⟩
  have h : read B 0 y = 0 := by
    apply Matrix.ext
    intro i j
    exact UedaLevi.levi_const (↑(0:ℝ)) _ _ _
  rw [h]
  exact Matrix.PosSemidef.zero

theorem Mild.sum {I : Type} {a : I → Y → ℝ} (s : Finset I) (h : ∀ i, Mild B (a i) y) :
    Mild B (∑ i ∈ s, a i) y := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Mild.zero B y
  | @insert i s hi ih => rw [Finset.sum_insert hi];exact (h i).add ih

theorem strict_sum {I : Type} [Fintype I] {a : I → Y → ℝ}
    (h : ∀ i, Mild B (a i) y) (i : I) (hs : (read B (a i) y).PosDef) :
    (read B (∑ j, a j) y).PosDef := by
  rw [← Finset.add_sum_erase _ a (Finset.mem_univ i)]
  have k := Mild.sum (Finset.univ.erase i) h
  rw [(h i).read_add k]
  exact hs.add_posSemidef k.positive

end
end ANNS.ChapterV.Affine
