module

public import ANNS.ChapterIII.CurveChangeLimit

/-! # ANNS III.2.142. A cluster point isolated in its fiber is a limit on a punctured curve -/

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

variable {W : Type} [TopologicalSpace W] [T2Space W] [T2Space Y] [CompactSpace Y]
    {p : Y → W} {f : X → Y} {w : W} {q : Y}

omit [CompactSpace Y] [T2Space Y] in
theorem cluster_projection (hp : Continuous p)
    (hf : Tendsto (p ∘ f) (𝓝[≠] x) (𝓝 w)) (hq : MapClusterPt q (𝓝[≠] x) f) :
    p q = w := by
  let L := 𝓝 q ⊓ map f (𝓝[≠] x)
  let _ : NeBot L := hq
  exact tendsto_nhds_unique (hp.continuousAt.tendsto.mono_left (show L ≤ 𝓝 q from inf_le_left))
    ((show Tendsto p (map f (𝓝[≠] x)) (𝓝 w) from by rw [tendsto_map'_iff];exact hf).mono_left
      inf_le_right)

include a in
theorem fiber_limit (hp : Continuous p) (hf : Tendsto (p ∘ f) (𝓝[≠] x) (𝓝 w))
    (hc : ∀ᶠ z in 𝓝[≠] x, ContinuousAt f z)
    (hq : MapClusterPt q (𝓝[≠] x) f) (hi : ∀ᶠ y in 𝓝 q, p y = w → y = q) :
    Tendsto f (𝓝[≠] x) (𝓝 q) := by
  apply tendsto_def.mpr
  intro U hu
  obtain ⟨V,hv,hv',hs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu hi)
  let G := interior V
  have hG : G ∈ 𝓝 q := interior_mem_nhds.mpr hv
  have c : IsCompact (V \ G) := hv'.isCompact.diff isOpen_interior
  have he : w ∉ p '' (V \ G) := by
    rintro ⟨y,⟨hy,hn⟩,hy'⟩
    exact hn (((hs hy).2 hy').symm ▸ mem_of_mem_nhds hG)
  have ha := hf.eventually ((c.image hp).isClosed.isOpen_compl.eventually_mem he)
  have hl : ∀ᶠ z in 𝓝[≠] x, ∀ᶠ u in 𝓝 z,f u ∈ G ↔ f z ∈ G := by
    filter_upwards [hc,ha] with z hz ht
    by_cases h : f z ∈ G
    · exact (hz.eventually (isOpen_interior.eventually_mem h)).mono fun _ he' => iff_of_true he' h
    have h' : f z ∉ V := fun hy => ht ⟨_,⟨hy,h⟩,rfl⟩
    exact (hz.eventually (hv'.isOpen_compl.eventually_mem h')).mono fun _ h₀ =>
      iff_of_false (fun hv => h₀ (interior_subset hv)) h
  exact (no_cut a x hl ((mapClusterPt_iff_frequently.mp hq) _ hG)).mono fun _ hz =>
    (hs (interior_subset hz)).1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange