module

public import Oka.CurveIndependent

/-! A coherent sheaf admits one frame on the punctured neighbourhood, of rank bounded by the fibre dimension at its centre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)


include c in
theorem punctured (h : Coherent B.R N) (p : Y) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ (I : Type) (_ : Fintype I) (s : I → Sec N V),
      Independent s p ∧ ∀ y ∈ V, y ≠ p → Spans s y ∧ Independent s y := by
  let P : ℕ → Prop := fun n => ∃ (V : Opens Y), p ∈ V ∧
    ∃ (I : Type) (_ : Fintype I) (s : I → Sec N V), Fintype.card I = n ∧
      ∀ y ∈ V, y ≠ p → Spans s y
  have hm : ∃ n, P n := by
    obtain ⟨U,hp,I,fi,s,hs⟩ := generating h.1 p
    exact ⟨_,U,hp,I,fi,s,rfl,fun y _ _ => spans_of_generates hs y⟩
  obtain ⟨U,hp,I,fi,s,he,hs⟩ := Nat.find_spec hm
  have hi : Independent s p := by
    by_contra hn
    obtain ⟨V,i,hv,r,hr⟩ := pivot c hn
    apply Nat.find_min hm ((smaller r).trans_eq he)
    refine ⟨V,hv,_,inferInstance,shrink (omitOne s r) i,rfl,?_⟩
    intro y hy hne
    exact Spans.shrink (hr y hy hne (hs y (i hy) hne)) i
  obtain ⟨V,i,hv,he'⟩ := independent_near h hp hi
  refine ⟨V,hv,I,fi,shrink s i,Independent.shrink hi i,?_⟩
  intro y hy hne
  exact ⟨Spans.shrink (hs y (i hy) hne) i,Independent.shrink (he' y hy) i⟩

theorem punctured_frame (h : Coherent B.R N) (p : Y) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ (I : Type) (_ : Fintype I) (s : I → Sec N V),
      Fintype.card I ≤ size c N p ∧
      ∀ (W : Opens Y) (i : W ≤ V), p ∉ W → Frame (shrink s i) := by
  obtain ⟨V,hv,I,fi,s,_,hs⟩ := punctured c h p
  obtain ⟨U,hu,he⟩ := upper c h.1 p
  obtain ⟨y,hy,hne⟩ := c.other (show p ∈ V ⊓ U from ⟨hv,hu⟩)
  obtain ⟨hg,hi⟩ := hs y hy.1 hne
  refine ⟨V,hv,I,fi,s,(size_eq c hy.1 hg (Independent.minimal hi)).symm.trans_le
    (he y hy.2),?_⟩
  intro W i hw
  apply frame_of
  intro z hz
  obtain ⟨hg,hi⟩ := hs z (i hz) (fun ez => hw (ez ▸ hz))
  exact ⟨Spans.shrink hg i,Independent.shrink hi i⟩

end Oka.Grauert.Curve
