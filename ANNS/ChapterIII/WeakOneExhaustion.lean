module

public import ANNS.ChapterIII.QConvexReduction
public import ANNS.ChapterIII.ExhaustionShift

/-! # ANNS III.2.153. Normalized smooth plurisubharmonic exhaustion for the complete metric construction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}
open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
variable {C : Atlas X} {D : Atlas Y} {a : ComplexGeometry.Chart X} {b : ComplexGeometry.Chart Y}
variable {R : LocRingSpC} {v : R.space → ℝ} {U : Set R.space}
open Potentials Exhaustion
variable {K : Set R.space} {a : IsComplexSpace R}

theorem weak_one_manifold (m : IsComplexManifold R) :
    QComplete (example_2_31_i m) .weak 1 ↔
      ∃ v : R.space → ℝ, m.chart.atlas.RealCOn ∞ v univ ∧ Exhausts v ∧
        m.chart.atlas.PshOn (Plane.ofReal v) univ := by
  rw [weak_one_complete]
  constructor
  · rintro ⟨v,d,e,p⟩
    exact ⟨v,(manifold_Ck m isOpen_univ).mp d,e,
      ((manifold_Ck_psh m isOpen_univ).mp p).2⟩
  rintro ⟨v,d,e,p⟩
  have b : m.chart.atlas.RealCOn 2 v univ :=
    fun x hx => by
      have i := d x hx
      unfold Atlas.RealCAt Atlas.RealCIn at i ⊢
      exact i.of_le (by simp)
  exact ⟨v,(manifold_Ck m isOpen_univ).mpr d,e,
    (manifold_Ck_psh m isOpen_univ).mpr ⟨b,p⟩⟩

theorem shift_weak (c : ℝ) (p : On A .weak q u W) :
    On A .weak q (fun y => u y + c) W := by
  let g := fun t : ℝ => t+c
  have d : deriv g = fun _ => (1 : ℝ) := funext fun t => ((hasDerivAt_id' t).add_const c).deriv
  intro y hy
  refine At.post (χ := g) (p y hy) (contDiff_id.add contDiff_const) ?_ ?_
  · intro t
    change (0 : ℂ) ≤ ↑(deriv g t)
    rw [d,Complex.zero_le_real]
    exact zero_le_one
  intro t
  rw [d,deriv_const]

theorem normalized_weak (h : QComplete a .weak q) :
    ∃ v : R.space → ℝ, CkOn (base a) ∞ v univ ∧ Exhausts v ∧
      On (base a) .weak q v univ ∧ (∀ c : ℝ, IsCompact {x | v x ≤ c}) ∧ ∀ x, 1 ≤ v x := by
  obtain ⟨v,d,e,p⟩ := h
  have b : Continuous v := continuous_iff_continuousAt.mpr fun x => CkAt.cont (d x trivial)
  obtain ⟨c,l⟩ := lower e b
  exact ⟨fun x => v x+c,smooth_post d (χ := fun t => t+c) (contDiff_id.add contDiff_const),
    shifted e c,shift_weak c p,closed_levels (shifted e c) (b.add continuous_const),
    fun x => le_trans (by norm_num : (1 : ℝ) ≤ 5) (l x)⟩

theorem metric_input (m : IsComplexManifold R) (h : QComplete (example_2_31_i m) .weak 1) :
    ∃ v : R.space → ℝ, m.chart.atlas.RealCOn ∞ v univ ∧
      m.chart.atlas.PshOn (Plane.ofReal v) univ ∧ Exhausts v ∧
      (∀ c : ℝ, IsCompact {x | v x ≤ c}) ∧ ∀ x, 1 ≤ v x := by
  obtain ⟨v,d,e,p,k,b⟩ := normalized_weak h
  exact ⟨v,(manifold_Ck m isOpen_univ).mp d,
    ((manifold_Ck_psh m isOpen_univ).mp (on_weak_one.mp p)).2,e,k,b⟩

open scoped Manifold in
theorem metric_input_smooth (m : IsComplexManifold R) (d : m.chart.atlas.Pure n)
    (h : QComplete (example_2_31_i m) .weak 1) :
    letI := d.charted
    ∃ v : R.space → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v ∧
      m.chart.atlas.PshOn (Plane.ofReal v) univ ∧ Exhausts v ∧
      (∀ c : ℝ, IsCompact {x | v x ≤ c}) ∧ ∀ x, 1 ≤ v x := by
  let := d.charted
  obtain ⟨v,b,l,e,k,r⟩ := metric_input m h
  exact ⟨v,(d.realCOn_iff).mp b,l,e,k,r⟩

end ANNS.ChapterIII.QConvexity

