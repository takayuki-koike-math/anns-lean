module

public import ANNSUedaBridge.AffineChern
public import ANNS.ChapterIII.DisplayCocycle

/-! # ANNS V.4.10. Unitary gauges on the given holomorphic line, via III.2.131. -/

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

open ANNS.ChapterII HolBundle HolBundle.Presentation
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open CategoryTheory
open HolBundle.Presentation.Dolbeault.ScalarForms.Smooth
open HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness
attribute [local instance] OrderedCech.has_ext
namespace LinearPart

variable {L : HolBundle.Object A 1} {x : X}

abbrev coeff (a b : L.data.Display) := a.coefficient b 0 0

theorem multiply (a b c : L.data.Display) (hb : x ∈ b.base) :
    coeff (L := L) a b x * coeff (L := L) b c x = coeff (L := L) a c x := by
  simpa only [Fin.sum_univ_one] using (a.coefficient_comp b c hb 0 0).symm

theorem invert (a b : L.data.Display) (ha : x ∈ a.base) (hb : x ∈ b.base) :
    coeff (L := L) a b x * coeff (L := L) b a x = 1 := by
  rw [multiply (L := L) a b a hb,coeff,Display.coefficient,
    a.frame.read_write (a.valid ha),Pi.single_eq_same]

/-- Actual compatible frames of the original line bundle, obtained with
the construction proving III.2.131. -/
theorem frames [CompactSpace X] [T2Space X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) (ht : Torsion L) :
    ∃ d : X → L.data.Display, (∀ x, x ∈ (d x).base) ∧
      Flat (fun i => (d i).base) (fun i j => coeff (L := L) (d i) (d j)) := by
  let := Serre.compact_countable A
  obtain ⟨h⟩ := L.data.metric_exists_countable
  obtain ⟨f,hr,he⟩ := Flatness.potential h (fun _ hw => flat_potential g hg hw) ht.vanish
  choose d hd hb hw using adjusted_frames h f hr he
  have hn (i j : X) (z) (hi : z ∈ (d i).base) (hj : z ∈ (d j).base) :
      ‖coeff (L := L) (d i) (d j) z‖ = 1 :=
    norm_one h _ _ hi hj ((hw i z ((d i).valid hi)).trans (hw j z ((d j).valid hj)).symm)
  refine ⟨d,fun i => hb i (hd i),hn,?_,fun i j k _ _ hj _ =>
    multiply (L := L) (d i) (d j) (d k) hj⟩
  intro i j z hi hj
  apply near_constant ((d i).coefficient_good (d j) 0 0 hi hj)
  filter_upwards [(d i).base.isOpen.mem_nhds hi,(d j).base.isOpen.mem_nhds hj]
    with y hy hz using hn i j y hy hz

end LinearPart

end
end ANNS.ChapterV.Affine
