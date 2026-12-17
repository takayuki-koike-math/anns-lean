module

public import ANNS.ChapterIII.ImageEquations
public import ANNS.ChapterIII.LocalEmbedding
public import ANNS.ChapterIII.IndependentEquations

/-! # ANNS III.2.9. From immersion germs to the actual embedded image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Function Topology

variable {a : Chart X} {b : Chart Y}

open Slice

/-- The subspace topology is precisely what allows one to exclude other branches. -/
theorem Embedding.on_image (hf : A.Embedding B F) {P : Y → Prop}
    (h : ∀ᶠ u in 𝓝 x, P (F u)) : ∀ᶠ y in 𝓝 (F x), y ∈ range F → P y := by
  rw [hf.embedding.isInducing.nhds_eq_comap] at h
  filter_upwards [eventually_comap.mp h] with y hy
  rintro ⟨z,rfl⟩
  exact hy z rfl

theorem Embedding.equations_at (hf : A.Embedding B F) (x : X) :
    ∃ r, B.dim (F x) = r+A.dim x ∧
      IndependentEquations B (⟨F x,mem_range_self x⟩ : range F) r := by
  let a := A.chart x
  let b := B.chart (F x)
  have ha : x ∈ a.e.source := A.mem _
  have hb : F x ∈ b.e.source := B.mem _
  have hd : a.coord b F (a.e x) = b.e (F x) := Chart.coord_at ha
  obtain ⟨r,hn,g,Q,hg,hp,hQ,hs,ht,he⟩ :=
    image_equations (hf.immersion x).1.2 (hf.immersion x).2
  rw [hd] at hg hp hQ hs he
  refine ⟨r,hn,b,B.admits_chart _,hb,Q,hQ,
    (independent_differentials hQ.differentiableAt).mpr hs,?_⟩
  have h₁ : ∀ᶠ y in 𝓝 (F x), y ∈ range F → Q (b.e y) = 0 := by
    apply hf.on_image
    filter_upwards [(a.e.continuousAt ha).eventually ht,a.e.open_source.eventually_mem ha]
      with z hz hu
    rwa [Chart.coord_at hu] at hz
  have hr : ContinuousAt (a.e.symm ∘ g ∘ b.e) (F x) :=
    (Chart.reassemble hb ha hg hp).1
  have h₂ : ∀ᶠ y in 𝓝 (F x), F (a.e.symm (g (b.e y))) ∈ b.e.source := by
    refine hr.eventually (show ∀ᶠ z in 𝓝 ((a.e.symm ∘ g ∘ b.e) (F x)), F z ∈ b.e.source from ?_)
    change g (b.e (F x)) = a.e x at hp
    rw [Function.comp_apply,Function.comp_apply,hp,a.e.left_inv ha]
    exact (hf.immersion x).1.1.eventually (b.e.open_source.eventually_mem hb)
  filter_upwards [h₁,(b.e.continuousAt hb).eventually he,b.e.open_source.eventually_mem hb,h₂]
    with y hy hz hu hv
  exact ⟨hy,fun hq ↦ ⟨_,b.e.injOn hv hu (hz.mp hq).symm⟩⟩

theorem Embedding.equations (hf : A.Embedding B F) (p : range F) :
    ∃ r, IndependentEquations B p r := by
  obtain ⟨_,x,rfl⟩ := p
  obtain ⟨r,_,h⟩ := hf.equations_at x
  exact ⟨r,h⟩

theorem ProperEmbedding.image (hf : A.ProperEmbedding B F) :
    IsSubmanifold B (range F) :=
  definition_2_7.mpr ⟨hf.proper.isClosedMap.isClosed_range,hf.toEmbedding.equations⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
