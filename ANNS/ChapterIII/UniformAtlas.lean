module

public import ANNS.ChapterIII.UniformPlane

/-! # ANNS III.2.176. Passing from plane embeddings to biholomorphic atlases. -/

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

theorem disk_iff (z : ℂ) : z ∈ (disk : Set ℂ) ↔ z ∈ unit :=
  inside.symm

theorem disk_lift {k : X → disk} (h : A.Regular line (Subtype.val ∘ k)) :
    A.Regular diskAtlas k := by
  intro y
  apply (Atlas.regularAt_iff (diskAtlas.admits_chart (k y)) (diskAtlas.mem (k y))).mpr
  exact ⟨Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr (h y).1,fun _ => line_iff.mp (h y)⟩

theorem plane_of_range (b₁ : A.Pure 1) (h : A.Regular line F) (hi : Injective F)
    (he : range F = univ) : Nonempty (A.Biholo line) := by
  let e := Equiv.ofBijective F ⟨hi,range_eq_univ.mp he⟩
  refine ⟨⟨e,h,fun z => ?_⟩⟩
  obtain ⟨y,rfl⟩ := e.surjective z
  exact regular_inverse b₁ h hi (j:=e.symm) e.symm_apply_apply y

theorem disk_of_range (b₁ : A.Pure 1) (h : A.Regular line F) (hi : Injective F)
    (he : range F = unit) : Nonempty (A.Biholo diskAtlas) := by
  have hf (x : X) : F x ∈ (disk : Set ℂ) := (disk_iff _).mpr (he ▸ mem_range_self x)
  let k : X → disk := fun y => ⟨F y,hf y⟩
  have hk : Bijective k := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),fun y => ?_⟩
    obtain ⟨x,hx⟩ := show y.val ∈ range F from he.symm ▸ (disk_iff _).mp y.property
    exact ⟨x,Subtype.ext hx⟩
  let e := Equiv.ofBijective k hk
  have : Nonempty X := ⟨e.symm Tangent.origin⟩
  let j := invFun F
  have hl : LeftInverse j F := leftInverse_invFun hi
  have hc : (e.symm : disk → X) = j ∘ Subtype.val := by
    funext z
    obtain ⟨x,rfl⟩ := e.surjective z
    exact (e.symm_apply_apply x).trans (hl x).symm
  refine ⟨⟨e,disk_lift h,?_⟩⟩
  rw [hc]
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  have hr : line.RegularAt A j ((e x).val) := regular_inverse b₁ h hi hl x
  exact Atlas.RegularAt.comp (F:=Subtype.val) (G:=j) (x:=e x) hr (TranslationCurve.disk_regular (e x))

theorem plane_or_disk [SimplyConnectedSpace X] (b₁ : A.Pure 1)
    (h : A.Regular line F) (hi : Injective F) :
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) := by
  by_cases he : range F = univ
  · exact .inl (plane_of_range b₁ h hi he)
  have e := regular_embedding b₁ h hi
  have hsc : IsSimplyConnected (range F) := by
    rw [← image_univ,e.toIsEmbedding.isSimplyConnected_image]
    exact (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨u,v,hu⟩ := riemann_mapping e.isOpen_range hsc he
  have hh : A.Regular line (u ∘ F) :=
    fun x => line_iff.mpr ((line_good.mpr (hu.forward _ (mem_range_self x))).comp (h x))
  refine .inr (disk_of_range b₁ hh ?_ ?_)
  · exact fun x y e => hi (hu.bijOn.injOn (mem_range_self x) (mem_range_self y) e)
  · rw [Set.range_comp]
    exact hu.bijOn.image_eq

end ANNS.ChapterIII.Uniformization
