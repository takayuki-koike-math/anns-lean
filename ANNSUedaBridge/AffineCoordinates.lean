module

public import ANNSUedaBridge.AffineLocal
public import ANNS.ChapterIII.PullbackChart

/-! # ANNS V.4.10. Detection of tangent vectors by a scalar coordinate pair. -/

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

open Wirtinger
variable {y : Y} {G L : Y → ℂ}

def pack (G L : Y → ℂ) (y : Y) : H 2 := fun i => if i = 0 then G y else L y

theorem pack_good (hg : B.Good G y) (hl : B.Good L y) : B.Good (pack G L) y := by
  rw [good_pi]
  intro i
  by_cases hi : i = 0
  · simpa [pack,hi] using hg
  simpa [pack,hi] using hl

theorem projection_good {n : ℕ} (i : Fin n) (z : H n) :
    (plain n).Good (fun w => w i) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt z

def plainD (B : Atlas Y) (f : Y → ℂ) (y : Y) (v : H (B.chart y).dim) :=
  D (f ∘ (B.chart y).e.symm) ((B.chart y).e y) v

theorem detect (hg : B.Good G y) (hl : B.Good L y)
    {ι : H 2 → Y} (hi : (plain 2).RegularAt B ι (pack G L y))
    (he : ι ∘ pack G L =ᶠ[𝓝 y] id) (v : H (B.chart y).dim)
    (hu : plainD B G y v = 0) (hw : plainD B L y v = 0) : v = 0 := by
  let a := B.chart y
  let F := pack G L ∘ a.e.symm
  have h := pack_good hg hl
  have hm := (left_inverse_iff (regular_plain.mpr h)).mpr ⟨ι,hi,he⟩
  have hin : Injective (fderiv ℂ F (a.e y)) := hm.2
  have ha : AnalyticAt ℂ F (a.e y) := h
  have hh (i : Fin 2) :
      D (fun z => F z i) (a.e y) v = fderiv ℂ F (a.e y) v i := by
    let p := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i)
    change D (p ∘ F) (a.e y) v = _
    rw [D_holomorphic (p.differentiableAt.comp _ ha.differentiableAt),
      fderiv_comp _ p.differentiableAt ha.differentiableAt,p.fderiv]
    rfl
  apply hin
  rw [map_zero]
  funext i
  rw [← hh]
  by_cases hi' : i = 0
  · simpa [F,pack,hi',plainD,Function.comp_def,a] using hu
  simpa [F,pack,hi',plainD,Function.comp_def,a] using hw

end
end ANNS.ChapterV.Affine
