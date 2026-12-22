module

public import ANNS.ChapterIII.QConvexGerms
public import ANNS.ChapterIII.PshManifoldAgreement

/-! # ANNS III.2.150. The pointwise chart test and its exact comparison with the reduced-space definition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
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

def InChart (a : ComplexGeometry.Chart X) (s : Strength) (q : ℕ) (u : X → ℝ) (x : X) : Prop :=
  Test s q (u ∘ a.e.symm) (a.e x)

def Pointwise (C : Atlas X) (s : Strength) (q : ℕ) (u : X → ℝ) (x : X) : Prop :=
  InChart (C.chart x) s q u x

theorem InChart.comp {v : Y → ℝ} {F : X → Y}
    (d : InChart b s q v (F x)) (e : ComplexGeometry.Chart.RegularAt a b F x)
    (j : Function.Injective (a.deriv b F x)) (i : x ∈ a.e.source) (t : F x ∈ b.e.source) :
    InChart a s q (v ∘ F) x := by
  have h : Test s q (v ∘ b.e.symm) (a.coord b F (a.e x)) := by
    rw [ComplexGeometry.Chart.coord_at i]
    exact d
  have p : Test s q ((v ∘ b.e.symm) ∘ a.coord b F) (a.e x) :=
    ⟨h.1.comp _ (e.2.contDiffAt.restrict_scalars ℝ), immersion_pull h.1 e.2 j h.2⟩
  apply p.congr
  filter_upwards [(a.e.tendsto_symm i).eventually
    (e.1.eventually (b.e.eventually_left_inverse t))] with y hy
  exact congrArg v hy

theorem Pointwise.pull {v : Y → ℝ} {F : X → Y}
    (d : Pointwise D s q v (F x)) (e : C.ImmersionAt D F x) :
    Pointwise C s q (v ∘ F) x :=
  InChart.comp d e.1 e.2 (C.mem _) (D.mem _)

theorem chart_iff (j : C.Admits a) (i : x ∈ a.e.source) :
    Pointwise C s q u x ↔ InChart a s q u x := by
  obtain ⟨h,g⟩ := j x i
  have e : id ∘ id =ᶠ[𝓝 x] id := EventuallyEq.rfl
  exact ⟨fun p => InChart.comp p g
    (ComplexGeometry.Chart.deriv_left_inverse g h i (C.mem x) e).injective i (C.mem x),
    fun p => InChart.comp p h
    (ComplexGeometry.Chart.deriv_left_inverse h g (C.mem x) i e).injective (C.mem x) i⟩

theorem atlas_iff (o : IsOpen W) :
    On C.oka s q u W ↔ ∀ x ∈ W, Pointwise C s q u x := by
  constructor
  · intro h x i
    have a := C.admits_chart x
    obtain ⟨S,p,j,g,d,e⟩ := a.germ (C.mem x)
      ((at_iff_patch (a.patch (C.mem x))).mp (h x i))
    exact (d _ j).congr e.symm
  intro h x i
  have a := C.admits_chart x
  refine a.germ_back (C.mem x) (Atlas.open_coords _ o) (Atlas.mem_coords (C.mem x) i) ?_
  intro z hz
  have t := (chart_iff a ((C.chart x).e.map_target hz.1)).mp (h _ hz.2)
  unfold InChart at t
  rwa [(C.chart x).e.right_inv hz.1] at t

theorem manifold_iff (a : IsComplexManifold R) (o : IsOpen U) :
    On (Potentials.base (example_2_31_i a)) s q v U ↔
      ∀ x ∈ U, Pointwise a.chart.atlas s q v x :=
  (Potentials.same_manifold a).iff_on.trans (atlas_iff o)

theorem reduction_iff (a : IsComplexSpace R) :
    On (Potentials.base a) s q v U ↔
      On (Potentials.base (Reduction.complex a)) s q (v ∘ Reduction.topology R)
        (Reduction.topology R ⁻¹' U) :=
  Potentials.reduction_on a

end ANNS.ChapterIII.QConvexity
