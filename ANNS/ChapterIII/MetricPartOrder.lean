module

public import ANNS.ChapterIII.MetricPenaltyJet

/-! # ANNS III.2.113. Local curvature in a common display, including the exact penalty term. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}
open HolBundle.Presentation.Hodge
open OneOne Bidegree.FiberHodge KodairaEmbedding Hypersurface Levi
open scoped Matrix
variable {m : ℕ} {G R S : OneOne.Mat n} {c d : ℝ}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : L.Metric) {ε : X → ℝ}
open Plurisubharmonic.Chain
variable {k : ℕ}

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s)
variable (i : WeightChart L) (u : L.Display)

def inFrame (j : ℕ) := fun z : H u.dim =>
  a.part i j (u.e.symm z) + s.reference.weight u (u.e.symm z)

theorem inFrame_smooth (hi : i ∈ a.indices x) (hu : x ∈ u.base) (j : ℕ) :
    ContDiffAt ℝ ∞ (a.inFrame i u j) (u.e x) := by
  have hm : i ∈ a.indices (u.e.symm (u.e x)) := by rwa [u.e.left_inv (u.source hu)]
  exact (a.part_smooth u (u.to_domain hu) hm j).add (weight_in s.reference u u hu hu)

theorem inFrame_formula (j : ℕ) :
    a.inFrame i u j =
      ((s.mollified i.a i.z i.r i.R j ∘ (i.a.e ∘ u.e.symm)) +
        ((s.reference.weight u - s.reference.weight i.a) ∘ u.e.symm)) -
          a.penalty i ∘ u.e.symm := by
  funext z
  simp only [inFrame,part,WeightChart.relative,WeightChart.raw,
    Function.comp_apply,Pi.sub_apply,Pi.add_apply]
  ring

theorem inFrame_matrix (hi : i ∈ a.indices x) (hu : x ∈ u.base) (j : ℕ) :
    Strict.matrix (a.inFrame i u j) (u.e x) =
      Strict.matrix (s.mollified i.a i.z i.r i.R j ∘ (i.a.e ∘ u.e.symm)) (u.e x) +
        a.minusJet i u (u.e x) := by
  have ha := (a.in_region i (a.mem_indices.mp hi)).1
  have hf := ((i.raw_smooth s j).contDiffAt.comp (u.e x)
    (coordinate_change u i.a hu ha)).of_le (m := 2) (by simp)
  have hs := (shift_smooth s.reference i.a u ha hu).of_le (m := 2) (by simp)
  have hp := (a.penalty_smooth i u (u.to_domain hu)).of_le (m := 2) (by simp)
  have hc : ContDiffAt ℝ 2 ((s.mollified i.a i.z i.r i.R j ∘ (i.a.e ∘ u.e.symm)) +
      ((s.reference.weight u - s.reference.weight i.a) ∘ u.e.symm)) (u.e x) := hf.add hs
  rw [a.inFrame_formula,Strict.matrix_sub hc hp,Strict.matrix_add hf hs,
    shift_zero _ _ _ ha hu,add_zero,sub_eq_add_neg]
  rfl

theorem inFrame_bound (hp : s.Semipositive) (hi : i ∈ a.indices x) (hu : x ∈ u.base)
    (h : (a.minusJet i u (u.e x) - (c : ℂ) • (u.baseMetric g).m (u.e x)).PosSemidef)
    (j : ℕ) :
    (Strict.matrix (a.inFrame i u j) (u.e x) -
      (c : ℂ) • (u.baseMetric g).m (u.e x)).PosSemidef := by
  have hx := a.in_region i (a.mem_indices.mp hi)
  have hl := frame_pull g i.a u hx.1 hu
    ((i.raw_smooth s j).contDiffAt.of_le (by simp))
    (c := 0) (by simpa using i.raw_matrix_nn s hp j hx)
  rw [Complex.ofReal_zero,zero_smul,sub_zero] at hl
  rw [a.inFrame_matrix i u hi hu j,add_sub_assoc]
  exact hl.add h

theorem inFrame_tail (hc : Continuous ε) (hs : SingularLower g s ε)
    (hi : i ∈ a.free x) (hu : x ∈ u.base) (hd : d < ε x) :
    ∀ᶠ j in atTop, (Strict.matrix (a.inFrame i u j) (u.e x) -
      (d : ℂ) • (u.baseMetric g).m (u.e x)).PosSemidef := by
  obtain ⟨hi',he⟩ := a.mem_free.mp hi
  have hx := a.in_region i (a.mem_indices.mp hi')
  filter_upwards [i.raw_matrix_tail s g hc hs hx hd] with j hj
  rw [a.inFrame_matrix i u hi' hu j,minusJet,a.zero_jet i u he hu,neg_zero,add_zero]
  exact frame_pull g i.a u hx.1 hu ((i.raw_smooth s j).contDiffAt.of_le (by simp)) hj

end Assembly

end ANNS.ChapterIII.MetricRegularization

