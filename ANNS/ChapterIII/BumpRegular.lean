module

public import ANNS.ChapterIII.BumpStrictDefiner

/-! # ANNS III.2.158. Stability of the defining differential on compact sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}
variable {a : Coordinate A} {s : Site A} {K : Set X}

namespace Smooth

theorem at_source (h : Smooth A v) (i : p ∈ a.e.source) :
    ContDiffAt ℝ ∞ (v ∘ a.e.symm) (a.e p) := h a _ (a.e.map_source i)

theorem cont (h : Smooth A v) (i : p ∈ a.e.source) : ContinuousAt v p := by
  apply ((h.at_source i).continuousAt.comp (a.e.continuousAt i)).congr
  filter_upwards [a.e.eventually_left_inverse i] with x hx
  exact congrArg v hx

theorem continuous (h : Smooth A v) (d : Coordinates A) : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨b,m⟩ := d x
  exact h.cont (a := b) m

theorem perturbed (h : Smooth A v) (m : Smooth A w) (t : ℝ) :
    Smooth A (fun x => v x - t * w x) :=
  fun b z hz => (h b z hz).sub (contDiffAt_const.mul (m b z hz))

theorem gradient (h : Smooth A v) (i : p ∈ a.e.source) :
    ContinuousAt (fun y => fderiv ℝ (v ∘ a.e.symm) (a.e y)) p :=
  ((h.at_source i).continuousAt_fderiv (by simp)).comp (a.e.continuousAt i)

theorem regular_open (h : Smooth A v) : IsOpen {y | Regular A v y} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨b,m,u⟩ := hx
  have r := (b.e.open_source.eventually_mem m).and ((h.gradient (a := b) m).eventually_ne u)
  obtain ⟨S,l,o,j⟩ := _root_.mem_nhds_iff.mp r
  exact ⟨S,fun _ hy => ⟨b,(l hy).1,(l hy).2⟩,o,j⟩

theorem regular_compact (h : Smooth A v) (m : Smooth A w) (k : IsCompact K)
    (l : ∀ y ∈ K, Regular A v y) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K, Regular A (fun x => v x - t * w x) y := by
  apply k.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨b,i,u⟩ := l x hx
  have r : ContinuousAt (fun z : ℝ × X => fderiv ℝ (v ∘ b.e.symm) (b.e z.2) -
      z.1 • fderiv ℝ (w ∘ b.e.symm) (b.e z.2)) (0,x) :=
    ((h.gradient (a := b) i).comp (f := fun z : ℝ × X => z.2) (x := (0,x)) continuousAt_snd).sub
      (continuousAt_fst.smul ((m.gradient (a := b) i).comp (f := fun z : ℝ × X => z.2) (x := (0,x)) continuousAt_snd))
  filter_upwards [continuousAt_snd.eventually (b.e.open_source.eventually_mem i),
    r.eventually_ne (y := 0) (by simpa using u)] with z hz q
  refine ⟨b,hz,?_⟩
  have e : DifferentiableAt ℝ (w ∘ b.e.symm) (b.e z.2) :=
    (m.at_source hz).differentiableAt (by simp)
  change fderiv ℝ (fun y => (v ∘ b.e.symm) y - (z.1 • (w ∘ b.e.symm)) y) (b.e z.2) ≠ 0
  rw [fderiv_fun_sub ((h.at_source hz).differentiableAt (by simp)) (e.const_smul z.1),
    fderiv_const_smul e]
  exact q

end Smooth

end ANNS.ChapterIII.Bumping.Support

