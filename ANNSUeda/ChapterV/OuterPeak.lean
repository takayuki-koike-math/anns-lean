module

public import ANNSUeda.ChapterV.Touching
public import ANNSUeda.ChapterV.BoundaryControl
public import ANNSUeda.ChapterV.PeakPropagation

/-! # ANNS V.4.2. Force a maximum to the outer boundary by local constancy. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

variable {U K : Set X} {x : X}

theorem outer_of_plateau [T2Space X] (hz : IsClosed Z)
    (hk : IsCompact K) (hne : (K \ Z).Nonempty) (ht : Touching Z K)
    (hv : UpperSemicontinuousOn v (K \ Z)) (hd : Tendsto v (punctured Z) atBot)
    (hl : ∀ y ∈ interior K \ Z,IsLocalMax v y → ∀ᶠ z in 𝓝 y,v z = v y) :
    OuterControl Z K v := by
  obtain ⟨p,hp,hm⟩ := maximum_off_center hk hne hv hd
  by_contra hn
  let S := {y | y ∈ K \ Z ∧ v p ≤ v y}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,he⟩
    have hy' : y ∈ interior K \ Z := by
      refine ⟨?_,hy.2⟩
      by_contra hi
      exact hn ⟨y,⟨hy.1,hi⟩,hy.2,fun _ h => (hm h).trans he⟩
    have ho := (isOpen_interior.sdiff hz).mem_nhds hy'
    have hmax : IsLocalMax v y := by
      filter_upwards [ho] with z hz
      exact (hm ⟨interior_subset hz.1,hz.2⟩).trans he
    filter_upwards [ho,hl y hy' hmax] with z hz heq using
      ⟨⟨interior_subset hz.1,hz.2⟩,he.trans_eq heq.symm⟩
  obtain ⟨W,ho,hZ,hh⟩ := eventually_punctured.mp (hd.eventually (eventually_lt_atBot (v p)))
  have hsub : K \ W ⊆ K \ Z := fun _ h => ⟨h.1,fun h' => h.2 (hZ h')⟩
  have heq : S = {y | y ∈ K \ W ∧ v p ≤ v y} := by
    ext y
    exact ⟨fun h => ⟨⟨h.1.1,fun he => (hh y ⟨he,h.1.2⟩).not_ge h.2⟩,h.2⟩,
      fun h => ⟨hsub h.1,h.2⟩⟩
  have hclosed : IsClosed S := by
    rw [heq]
    exact (compact_ge (hk.diff ho) (hv.mono hsub) (v p)).isClosed
  obtain ⟨x,hx,hx'⟩ := ht S ⟨hclosed,hs⟩ ⟨p,hp.1,hp,le_rfl⟩
  exact hx'.1.2 hx

end
end ANNS.ChapterV
