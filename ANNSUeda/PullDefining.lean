module

public import ANNSUeda.LocalDivision

/-! # ANNS IV.8.13. Transporting defining equations across holomorphic germs. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] {D : Set Y}
  {J K : Type} {Ω : Set X} {Ψ : Set Y} {F : X → Y} {G : Y → X}

/-- A local inverse on the left is enough. No relation between
the auxiliary fibrations or foliations is assumed. -/
structure PairMap (C : Set X) (D : Set Y) (F : X → Y) (G : Y → X) where
  U : Set X
  V : Set Y
  hU : IsOpen U
  hV : IsOpen V
  left : C ⊆ U
  right : D ⊆ V
  forward : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F U
  backward : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ G V
  center : MapsTo F C D
  inverse_center : MapsTo G D C
  inverse : LeftInvOn G F U

namespace PairMap
variable (H : PairMap C D F G) (A : Cover C J Ω) (B : Cover D K Ψ)

def patch (i : K) : Set X := H.U ∩ F ⁻¹' B.domain i

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem patch_open (i : K) : IsOpen (H.patch B i) :=
  H.forward.continuousOn.isOpen_inter_preimage H.hU (B.isOpen i)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem pull_hol (i : K) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (B.coord i ∘ F) (H.patch B i) :=
  (B.holomorphic i).comp (H.forward.mono inter_subset_left) (fun _ h => h.2)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem pull_zero (i : K) (x : X) (hx : x ∈ H.patch B i) :
    (B.coord i ∘ F) x = 0 ↔ x ∈ C := by
  rw [comp_apply,B.zero_iff i (F x) hx.2]
  exact ⟨fun hd => H.inverse hx.1 ▸ H.inverse_center hd,fun hc => H.center hc⟩

include A in
theorem pull_gen (i : K) (x : X) (hx : x ∈ C ∩ H.patch B i) :
    Ideal.span {(Main.scalarPointGerm (H.patch B i) (H.patch_open B i) (B.coord i ∘ F)
      (H.pull_hol B i) x hx.2)} = ideal C x := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.covers hx.1)
  let W := H.V ∩ G ⁻¹' A.domain j
  have hw : IsOpen W := H.backward.continuousOn.isOpen_inter_preimage H.hV (A.isOpen j)
  have he := H.inverse hx.2.1
  have hf : F x ∈ W := ⟨H.right (H.center hx.1),show G (F x) ∈ _ by rwa [he]⟩
  have hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (A.coord j ∘ G) W :=
    (A.holomorphic j).comp (H.backward.mono inter_subset_left) (fun _ h => h.2)
  have hz : ∀ y ∈ D ∩ W, (A.coord j ∘ G) y = 0 :=
    fun _ hy => (A.zero_iff j _ hy.2.2).mpr (H.inverse_center hy.1)
  obtain ⟨V,a,hV,hfV,_,ha,ee⟩ :=
    divideAt B i hw hg hz (p := F x) ⟨H.center hx.1,hx.2.2,hf⟩
  let L := H.U ∩ F ⁻¹' V
  have hl : IsOpen L := H.forward.continuousOn.isOpen_inter_preimage H.hU hV
  have hm : x ∈ L := ⟨hx.2.1,hfV⟩
  have hk : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (a ∘ F) L :=
    ha.comp (H.forward.mono inter_subset_left) (fun _ h => h.2)
  apply generates_of_local_division A j (H.patch_open B i) (H.pull_hol B i)
    (fun y hy => (H.pull_zero B i y hy.2).mpr hy.1) (p := x) ⟨hx.1,hj,hx.2⟩ hl hm hk
  filter_upwards [hl.mem_nhds hm] with y hy
  simpa only [comp_apply,H.inverse hy.1] using ee (F y) hy.2

def pullCover (A : Cover C J Ω) : Cover C K (⋃ i, H.patch B i) where
  ambient_isOpen := isOpen_iUnion (H.patch_open B)
  domain := H.patch B
  isOpen := H.patch_open B
  subordinate := subset_iUnion _
  covers x hx := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (B.covers (H.center hx))
    exact mem_iUnion.mpr ⟨j,H.left hx,hj⟩
  coord i := B.coord i ∘ F
  holomorphic := H.pull_hol B
  zero_iff := H.pull_zero B
  generates := H.pull_gen A B

end PairMap

end
end ANNS.ChapterIV.SmoothCurve
