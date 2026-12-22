module

public import ANNSUeda.ChapterV.PeakPropagation

/-! # ANNS V.4.6(ii). A compact superlevel with the center filled in. -/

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


variable {U : Set X}

/-- Choose the cutoff strictly above all values on the outer boundary of
an auxiliary compact neighborhood. The values of φ on Z do not enter. -/
theorem superlevel [T2Space X] [LocallyCompactSpace X] (hc : IsCompact Z)
    (ho : IsOpen U) (hs : Z ⊆ U) (hφ : ContinuousOn φ (U \ Z))
    (hd : Diverges Z φ) :
    ∃ K V : Set X,IsCompact K ∧ Z ⊆ interior K ∧ IsOpen V ∧
      K \ Z ⊆ V ∧ V ⊆ U \ Z ∧
      ∀ x ∈ K \ Z,∀ y ∈ V,φ x ≤ φ y → y ∈ K \ Z := by
  obtain ⟨L,hL,hi,hsub⟩ := exists_compact_between hc ho hs
  have hb : L \ interior L ⊆ U \ Z :=
    fun _ h => ⟨hsub h.1,fun h' => h.2 (hi h')⟩
  obtain ⟨M,hM⟩ := (hL.diff isOpen_interior).bddAbove_image (hφ.mono hb)
  let S := {x | x ∈ U \ Z ∧ φ x < M + 1}
  have hopen : IsOpen S := open_lt (ho.sdiff hc.isClosed) hφ.upperSemicontinuousOn _
  let K := L \ S
  let V := interior L \ Z
  obtain ⟨W,hw,hz,hh⟩ := eventually_punctured.mp (hd.eventually (eventually_ge_atTop (M + 1)))
  have hwi : W ∩ interior L ⊆ K := by
    intro x hx
    exact ⟨interior_subset hx.2,fun hn => hn.2.not_ge (hh x ⟨hx.1,hn.1.2⟩)⟩
  have hge {x : X} (hx : x ∈ K \ Z) : M + 1 ≤ φ x :=
    le_of_not_gt (fun h => hx.1.2 ⟨⟨hsub hx.1.1,hx.2⟩,h⟩)
  refine ⟨K,V,hL.diff hopen,(subset_inter hz hi).trans
    (interior_maximal hwi (hw.inter isOpen_interior)),isOpen_interior.sdiff hc.isClosed,?_,
    (fun _ h => ⟨hsub (interior_subset h.1),h.2⟩),?_⟩
  · intro x hx
    refine ⟨?_,hx.2⟩
    by_contra hn
    have hle : φ x ≤ M := hM ⟨x,⟨hx.1.1,hn⟩,rfl⟩
    linarith [hge hx]
  · intro x hx y hy hxy
    exact ⟨⟨interior_subset hy.1,fun h => h.2.not_ge ((hge hx).trans hxy)⟩,hy.2⟩

end
end ANNS.ChapterV
