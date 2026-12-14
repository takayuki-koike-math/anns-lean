module

public import ANNS.ChapterI.ComplexTorusFlatGeometry
public import ANNS.ChapterI.AdditiveCoveringChartTransitions
public import ANNS.ChapterI.TorusLocalMeasure

/-! # A proved oriented flat torus atlas with volume-preserving chart inverses

The existing quotient charts are restricted to open boxes lying in one
fundamental cell. They still cover the torus, have transition determinant
one, and push Euclidean chart volume to restricted Haar measure.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology ChartedSpace
open scoped ContDiff Manifold

namespace ANNS.ComplexTorusNative
open WeakWirtinger

def smallBox {n : ℕ} (a : Space n) : Set (Space n) :=
  (ComplexTorus.coordinates n) ⁻¹' Set.univ.pi (fun i ↦
    Ioo (ComplexTorus.coordinates n a i-1/2) (ComplexTorus.coordinates n a i+1/2))

theorem smallBox_open {n : ℕ} (a : Space n) : IsOpen (smallBox a) :=
  (isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)).preimage (ComplexTorus.coordinates n).continuous

theorem mem_smallBox {n : ℕ} (a : Space n) : a ∈ smallBox a := by
  intro i _
  constructor <;> linarith

theorem smallBox_subset_cell {n : ℕ} (a : Space n) :
    smallBox a ⊆ fundamentalCell (fun i ↦ ComplexTorus.coordinates n a i-1/2) := by
  intro x hx i hi
  have h := hx i hi
  exact ⟨h.1,by linarith [h.2]⟩

def smallChart {n : ℕ} (a : Space n) : OpenPartialHomeomorph (TorusL2.Torus (2*n)) (Space n) :=
  ((covering n).liftChart a).trans (OpenPartialHomeomorph.ofSet (smallBox a) (smallBox_open a))

theorem smallChart_symm {n : ℕ} (a : Space n) :
    ⇑(smallChart a).symm=⇑(ComplexTorus.quotient n) := (covering n).liftChart_symm a

theorem smallChart_smooth {n : ℕ} (a : Space n) :
    smallChart a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Space n) ∞ (TorusL2.Torus (2*n)) := by
  rw [smallChart,OpenPartialHomeomorph.trans_of_set']
  exact restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ,Space n))
    ((covering n).liftChart_mem_maximalAtlas a)
    (((covering n).liftChart a).isOpen_inter_preimage (smallBox_open a))

theorem quotient_mem_smallChart {n : ℕ} (a : Space n) :
    ComplexTorus.quotient n a ∈ (smallChart a).source := by
  have h := ((covering n).liftChart a).right_inv
    ((covering n).local_homeomorph.self_mem_localInverseAt_target (x := a))
  rw [(covering n).liftChart_symm] at h
  change (covering n).liftChart a (ComplexTorus.quotient n a)=a at h
  refine ⟨(covering n).local_homeomorph.apply_self_mem_localInverseAt_source,?_⟩
  change (covering n).liftChart a (ComplexTorus.quotient n a) ∈ smallBox a
  rw [h]
  exact mem_smallBox a

theorem smallChart_target_subset_cell {n : ℕ} (a : Space n) :
    (smallChart a).target ⊆ fundamentalCell (fun i ↦ ComplexTorus.coordinates n a i-1/2) :=
  fun _ hy ↦ smallBox_subset_cell a hy.1

theorem smallChart_cover (n : ℕ) : OrientedAtlasIntegral.OrientedCover (smallChart (n := n)) := by
  refine ⟨smallChart_smooth,?_,?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := ComplexTorus.quotient_surjective n x
    exact ⟨a,quotient_mem_smallChart a⟩
  · intro a b y hy
    rw [(covering n).transition_det _ _ (smallChart_symm a) (smallChart_symm b) hy]
    norm_num

theorem quotient_region_measurePreserving {n : ℕ} {a : Fin (2*n) → ℝ} {U : Set (Space n)}
    (hU : IsOpen U) (ha : U ⊆ fundamentalCell a) :
    MeasurePreserving (ComplexTorus.quotient n) (volume.restrict U)
      ((TorusL2.haar (2*n)).restrict (ComplexTorus.quotient n '' U)) := by
  have hV : IsOpen (ComplexTorus.coordinates n '' U) := (ComplexTorus.coordinates n).isOpenMap U hU
  have hsub : ComplexTorus.coordinates n '' U ⊆ TorusL2.cell a := by
    rintro y ⟨x,hx,rfl⟩
    exact ha hx
  have hmp := (TorusL2.quotient_region_measurePreserving hV hsub).comp
    ((ComplexTorus.coordinates_measurePreserving n).restrict_preimage hV.measurableSet)
  simpa only [preimage_image_eq _ (ComplexTorus.coordinates n).injective,image_image] using! hmp

theorem smallChart_measurePreserving {n : ℕ} (a : Space n) :
    MeasurePreserving (smallChart a).symm (volume.restrict (smallChart a).target)
      ((TorusL2.haar (2*n)).restrict (smallChart a).source) := by
  have hi : ComplexTorus.quotient n '' (smallChart a).target=(smallChart a).source := by
    rw [← smallChart_symm a]
    exact (smallChart a).symm.image_source_eq_target
  rw [smallChart_symm]
  simpa only [hi] using quotient_region_measurePreserving (smallChart a).open_target
    (smallChart_target_subset_cell a)

end ANNS.ComplexTorusNative
