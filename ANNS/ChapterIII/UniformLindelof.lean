module

public import ANNS.ChapterIII.CurveDiskClassification

/-! # ANNS III.2.176. Countability on a path connected cover, by lifting a family of paths. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open TopologicalSpace
open scoped unitInterval ContinuousMap

/-- The endpoint map on paths based at one point is onto the connected cover.
This keeps countability assumptions on the base only. -/
theorem cover_lindelof [SecondCountableTopology X] [PathConnectedSpace Y]
    (hp : IsCoveringMap G) : LindelofSpace Y := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let T := {a : C(I,X) // a 0 = G y}
  let H : C(I × T,X) := ⟨fun r => r.2.val r.1, 
    continuous_eval.comp ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst)⟩
  let f := ContinuousMap.const T y
  have h0 : ∀ a : T,H (0,a) = G (f a) := fun a => a.property
  let L := hp.liftHomotopy H f h0
  let endpt := fun a : T => L (1,a)
  have hc : Continuous endpt := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Surjective endpt := by
    intro w
    let γ := PathConnectedSpace.somePath y w
    let a : T := ⟨⟨G ∘ γ,hp.continuous.comp γ.continuous⟩,congrArg G γ.source⟩
    have he : (fun t : I => L (t,a)) = γ := by
      apply hp.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        γ.continuous _ 0
      · exact (hp.liftHomotopy_zero H f h0 a).trans γ.source.symm
      exact funext fun t => congrFun (hp.liftHomotopy_lifts H f h0) (t,a)
    exact ⟨a,(congrFun he 1).trans γ.target⟩
  have hi := isLindelof_univ.image hc
  rw [image_univ,hs.range_eq] at hi
  exact isLindelof_univ_iff.mp hi

theorem sigma_compact [Nonempty X] [LindelofSpace X] (b : A.Pure 1) : SigmaCompactSpace X := by
  let _ := b.charted
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H 1) X
  choose K hk hm using (exists_compact_mem_nhds : ∀ x : X, ∃ s, IsCompact s ∧ s ∈ 𝓝 x)
  obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hm x)⟩)
  exact ⟨K ∘ a,fun _ => hk _,eq_univ_of_univ_subset (ha.trans (iUnion_mono fun _ => interior_subset))⟩

end ANNS.ChapterIII.Uniformization
