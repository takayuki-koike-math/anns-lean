module

public import ANNS.ChapterIII.WeierstrassCoreWalls
public import ANNS.ChapterIII.WeierstrassHeightFlags

/-! # Simultaneous ambient triangulation over a neighborhood on the base -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Topology ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E X Y ι : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

theorem open_factor {i : X → Y} {e : Y → E} (he : IsEmbedding e)
    (h : IsOpenEmbedding (e ∘ i)) : IsOpenEmbedding i := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact he.continuous_iff.mpr h.continuous
  · exact fun _ _ hh => h.injective (congrArg e hh)
  intro S hS
  have eq : i '' S = e ⁻¹' ((e ∘ i) '' S) := by
    rw [image_comp,preimage_image_eq _ he.injective]
  rw [eq]
  exact (h.isOpenMap _ hS).preimage he.continuous

theorem restrict_open [T2Space Y] {j : X → Y} (hj : IsOpenEmbedding j) (T : Triangulation Y ι) :
    ∃ κ : Type, ∃ U : Triangulation X κ,
      ∀ {x y}, Shared U x y → Shared T (j x) (j y) := by
  obtain ⟨κ,R,hr⟩ := open_cells T hj.isOpen_range
  let c := hj.isEmbedding.toHomeomorph
  exact ⟨κ,along c R,fun {x y} he => hr (x := c x) (y := c y) he⟩

variable {V : Set E} {n : ℕ} [T2Space E]

theorem stack_near (hv : IsOpen V) (T : Triangulation V ι) {g : Fin n → V → ℝ}
    (hg : ∀ i, Continuous (g i)) (mg : ∀ x, Monotone (fun i => g i x))
    (he : ∀ i j, OnFaces T {x | g i x = g j x})
    (x : V) {W : Set ℝ} (hw : IsOpen W) :
    ∃ A : Set E, IsOpen A ∧ x.val ∈ A ∧ ∃ h : A ⊆ V,
      ∃ κ : Type, ∃ R : Triangulation (A ×ˢ W) κ,
        ∀ {p q}, Shared R p q →
          let u : V := ⟨p.val.1,h p.property.1⟩
          let v : V := ⟨q.val.1,h q.property.1⟩
          Shared T u v ∧ ∀ i, p.val.2 = g i u → q.val.2 = g i v := by
  obtain ⟨U,G,hu,hG,heq⟩ := interpolate T mg he
  obtain ⟨s,hs⟩ := core_near U x
  obtain ⟨κ,P,hp⟩ := core_stack U s hg mg G hG heq
  let A := (Subtype.val : V → E) '' interior (core U s)
  have ha : IsOpen A := hv.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hx : x.val ∈ A := ⟨x,mem_interior_iff_mem_nhds.mpr hs,rfl⟩
  have h : A ⊆ V := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have hc (p : A) : (⟨p.val,h p.property⟩ : V) ∈ core U s := by
    obtain ⟨z,hz,he'⟩ := p.property
    rw [show (⟨p.val,h p.property⟩ : V) = z from Subtype.ext he'.symm]
    exact interior_subset hz
  let j (p : A) : core U s := ⟨⟨p.val,h p.property⟩,hc p⟩
  let e (y : core U s) := y.val.val
  have he' : IsEmbedding e := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hj : IsOpenEmbedding j := open_factor he' ha.isOpenEmbedding_subtypeVal
  let l := Prod.map j (Subtype.val : W → ℝ) ∘ (Homeomorph.Set.prod A W)
  have hl : IsOpenEmbedding l :=
    (hj.prodMap hw.isOpenEmbedding_subtypeVal).comp (Homeomorph.Set.prod A W).isOpenEmbedding
  obtain ⟨τ,R,hr⟩ := restrict_open hl P
  refine ⟨A,ha,hx,h,τ,R,?_⟩
  intro p q hpq
  obtain ⟨h1,h2⟩ := hp (hr hpq)
  exact ⟨hu h1,h2⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
