module

public import ANNS.ChapterIII.CurveChangeRemovable

/-! # ANNS III.2.142. Biholomorphic comparison of compact smooth resolutions of a curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    (a : A.Pure 1) (x : X) {y : X}

open Reduction
variable (s u : Source R Z)
    (b : s.smooth.chart.atlas.Pure 1) (d : u.smooth.chart.atlas.Pure 1)
    [Nonempty (regularPart R Z)]

omit [Nonempty (regularPart R Z)] in
theorem equal_on_good {f g : s.domain.space → u.domain.space} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z,u.project (f z) = s.project z) (he' : ∀ z,u.project (g z) = s.project z) : f = g := by
  let _ := u.smooth.hausdorff
  have hd : Dense (s.good : Set s.domain.space) := s.modification.dense
  suffices ht : EqOn f g (s.good : Set s.domain.space) from
    funext fun z => ht.closure hf hg (hd z)
  intro z hz
  have h := s.good_iff.mp hz
  have h₁ := u.good_iff.mpr ((he z).symm ▸ h)
  have h₂ := u.good_iff.mpr ((he' z).symm ▸ h)
  have h₃ : (⟨f z,h₁⟩ : u.good) = ⟨g z,h₂⟩ :=
    u.good_embedding.injective ((he z).trans (he' z).symm)
  exact congrArg Subtype.val h₃

include b d in
theorem analytic_comparison [T2Space R.space] [CompactSpace u.domain.space] :
    ∃ f : s.domain.space → u.domain.space,s.smooth.chart.atlas.Regular u.smooth.chart.atlas f ∧
      ∀ z,u.project (f z) = s.project z := by
  choose f h h' using comparison_limit s u b d
  have he (z : s.domain.space) (hz : z ∈ s.good) : f z = s.change u z := by
    let _ := u.smooth.hausdorff
    let _ : NeBot (𝓝[≠] z) := (disk_symm_punctured b z).neBot
    exact tendsto_nhds_unique (h' z) ((s.change_regular u hz).1.tendsto.mono_left
      nhdsWithin_le_nhds)
  refine ⟨f,fun z => removable b z ?_ ?_,h⟩
  · exact continuousAt_iff_punctured_nhds.mpr ((h' z).congr'
      ((good_punctured s b z).mono fun y hy => (he y hy).symm))
  filter_upwards [good_punctured s b z] with y hy
  exact (s.change_regular u hy).congr ((s.good.isOpen.eventually_mem hy).mono
    fun w hw => (he w hw).symm)

include b d in
theorem compare (hR : IsComplexManifold R) [CompactSpace s.domain.space] [CompactSpace u.domain.space] :
    ∃ e : s.smooth.chart.atlas.object ≅ u.smooth.chart.atlas.object,
      e.hom ≫ toSurface u = toSurface s := by
  let _ := hR.hausdorff
  obtain ⟨f,hf,h⟩ := analytic_comparison s u b d
  obtain ⟨g,hg,k⟩ := analytic_comparison u s d b
  have h₁ : g ∘ f = id :=
    equal_on_good s s (hg.continuous.comp hf.continuous) continuous_id
      (fun z => (k _).trans (h _)) (fun _ => rfl)
  have h₂ : f ∘ g = id :=
    equal_on_good u u (hf.continuous.comp hg.continuous) continuous_id
      (fun z => (h _).trans (k _)) (fun _ => rfl)
  refine ⟨⟨Atlas.morphism hf,Atlas.morphism hg,?_,?_⟩,?_⟩
  · exact Functions.morphism_ext (TopCat.ext fun z => congrFun h₁ z)
  · exact Functions.morphism_ext (TopCat.ext fun z => congrFun h₂ z)
  apply (cancel_mono hR.chart.identification.inv).mp
  apply Functions.morphism_ext
  exact TopCat.ext fun z => congrArg hR.chart.identification.inv.val.base (h z)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange