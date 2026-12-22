module

public import ANNS.ChapterIII.CupLocalParameters
public import ANNS.ChapterI.SmoothLocalInverse

/-! # A signed simplex is a local homeomorphism on the interior -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents
open ANNS.ChapterIII.ComplexTangent

namespace ANNS.ChapterIII.IntersectionCup.TopParameters.Signed
open ComplexGeometry ComplexGeometry.Atlas.Paired

variable {M : TopCat.{0}} {A : Atlas M} {p : ℕ} {s : ModelSpace p → M} {o : ℤ}
    {V : Set (ModelSpace p)} {x : ModelSpace p}

/-- The paired-coordinate Jacobian is nonzero at each interior point.
Only a local representative of the parameter map is required. -/
theorem local_equiv (h : Signed A s o) (hx : x ∈ interior (simplex p)) :
    ∃ e : OpenPartialHomeomorph (ModelSpace p) M, x ∈ e.source ∧
      e.source ⊆ interior (simplex p) ∧ EqOn e s e.source := by
  obtain ⟨a,ha,⟨U,_,hu,hd,_⟩,rfl,hj⟩ := h
  let f := coordinateMap (a.e ∘ s)
  have hf : ContDiffOn ℝ ∞ f (interior (simplex (a.dim*2))) :=
    (join a.dim).symm.contDiff.comp_contDiffOn (hd.mono (interior_subset.trans hu))
  let L := fderiv ℝ f x
  have hn : LinearMap.det L.toLinearMap ≠ 0 := right_ne_zero_of_mul (hj x hx).ne'
  rw [← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot] at hn
  have hi : L.IsInvertible := by
    let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hn)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hn))
    exact ⟨E,rfl⟩
  obtain ⟨g,hg,hs,hf',_,_⟩ := SmoothLocalInverse.exists_coordinates isOpen_interior hf hx hi
  let e := g.trans ((join a.dim).toHomeomorph.toOpenPartialHomeomorph.trans a.e.symm)
  have he (y : Model a.dim) : join a.dim (g y) = a.e (s y) := by
    rw [hf' y]
    exact (join a.dim).apply_symm_apply _
  refine ⟨e,⟨hg,Set.mem_univ _,?_⟩,fun _ hy => hs hy.1,?_⟩
  · change join a.dim (g x) ∈ a.e.target
    rw [he]
    exact a.e.map_source (a.source (ha (interior_subset hx)))
  · intro y hy
    change a.e.symm (join a.dim (g y)) = s y
    rw [he,a.e.left_inv (a.source (ha (interior_subset (hs hy.1))))]

theorem local_injective (h : Signed A s o) (hx : x ∈ interior (simplex p)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ interior (simplex p) ∧ InjOn s U := by
  obtain ⟨e,he,hs,heq⟩ := h.local_equiv hx
  refine ⟨e.source,e.open_source,he,hs,?_⟩
  intro y hy z hz h
  exact e.injOn hy hz ((heq hy).trans (h.trans (heq hz).symm))

theorem map_nhds (h : Signed A s o) (hx : x ∈ interior (simplex p)) :
    Filter.map s (𝓝 x) = 𝓝 (s x) := by
  obtain ⟨e,he,_,heq⟩ := h.local_equiv hx
  have hu : e =ᶠ[𝓝 x] s := mem_of_superset (e.open_source.mem_nhds he) fun _ hy => heq hy
  rw [← Filter.map_congr hu,e.map_nhds_eq he,heq he]

theorem image_open (h : Signed A s o) (hV : IsOpen V) (hsub : V ⊆ interior (simplex p)) :
    IsOpen (s '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [← h.map_nhds (hsub hy)]
  exact Filter.image_mem_map (hV.mem_nhds hy)

theorem interior_open (h : Signed A s o) : IsOpen (s '' interior (simplex p)) :=
  h.image_open isOpen_interior Subset.rfl

end ANNS.ChapterIII.IntersectionCup.TopParameters.Signed
