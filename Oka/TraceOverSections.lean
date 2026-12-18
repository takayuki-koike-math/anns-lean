module

public import Oka.TraceOverDefinition

/-! How a change of both space and coefficients acts on sections defined near the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}
variable {Z : Set X} {W : Set Y} (t : Set.MapsTo i Z W)

open CompactTrace

theorem onSec_unit (W : Set Y) (F : AbSheaf Y) (U : Opens Y) :
    onSec W F U = AbOver.unitAt (incl W) F U := by
  unfold onSec
  rw [unit_eq]

theorem onSec_map (x : ASec F U) :
    aa (move i v t) (tr W U) (onSec W F U x) =
      onSec Z G (pre i U) (aa v U x) := by
  rw [onSec_unit,onSec_unit]
  exact AbOver.evaluate (incl W) (along i v t) x

include t in
theorem le (h : W ⊆ (U : Set Y)) : Z ⊆ (pre i U : Set X) :=
  fun _ hx => h (t hx)

theorem top (h : W ⊆ (U : Set Y)) (x : ASec F U) :
    aa (move i v t) ⊤ (restrictTop W F U h x) =
      restrictTop Z G (pre i U) (le i t h) (aa v U x) := by
  unfold restrictTop
  rw [AddMonoidHom.comp_apply,← rr_aa,onSec_map,AddMonoidHom.comp_apply]
  rfl

theorem restricted {P : Opens X} (h : W ⊆ (U : Set Y)) (x : ASec F U)
    (l : Z ⊆ (P : Set X)) (j : P ≤ pre i U) :
    aa (move i v t) ⊤ (restrictTop W F U h x) =
      restrictTop Z G P l (Cartan.rr G j (aa v U x)) :=
  (top i v t h x).trans (restrictTop_res l _ j _).symm
end Oka.Grauert.TraceOver
