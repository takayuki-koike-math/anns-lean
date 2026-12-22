module

public import ANNS.ChapterIII.WeierstrassPieces

/-! # Transport of compact semianalytic data into a single vector space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge ComplexTangent

variable {X I J : Type} [TopologicalSpace X] {C : X → Chart X} {A D : Set X} {n : ℕ}

def vectorChart (n : ℕ) (_ : H n) : Chart (H n) := ⟨n,OpenPartialHomeomorph.refl _⟩

def CompactSemianalytic {n : ℕ} (A : Set (H n)) : Prop :=
  IsCompact A ∧ Semianalytic (vectorChart n) A

theorem Semianalytic.inter (h : Semianalytic C A) (g : Semianalytic C D) :
    Semianalytic C (A ∩ D) := by
  let S : Bool → Set X := fun b => if b then A else D
  have hs : ∀ b, Semianalytic C (S b) := by
    intro b
    cases b
    · exact g
    exact h
  exact semianalytic_detected hs (locallyFinite_of_finite S)
    (fun _ _ e => and_congr (e true) (e false))

theorem Semianalytic.chart_image (h : Semianalytic C A) (ha : RealAtlas C n)
    (hk : IsCompact A) {p : X} (hp : A ⊆ (C p).e.source) :
    CompactSemianalytic ((C p).e '' A) := by
  let e := (C p).e
  have hc : IsCompact (e '' A) := hk.image_of_continuousOn (e.continuousOn.mono hp)
  refine ⟨hc,?_⟩
  intro v
  by_cases hv : v ∈ e '' A
  · obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨J,t,F,N,hF,hN,he⟩ := h x
    let c := Chart.coord (C p) (C x) id
    let G j := F j ∘ c
    have hg (j) : AnalyticAt ℝ (G j) (e x) :=
      (hF j).comp_of_eq (ha.2.2 p x x (hp hx) (ha.2.1 x)) (Chart.coord_at (hp hx))
    let B := e.target ∩ e.symm ⁻¹' N
    have hb : B ∈ 𝓝 (e x) := inter_mem (e.open_target.mem_nhds (e.map_source (hp hx)))
      (e.tendsto_symm (hp hx) hN)
    have eq (u : H (C p).dim) (hu : u ∈ B) : u ∈ e '' A ↔ e.symm u ∈ A := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        rwa [e.left_inv (hp hy)]
      exact fun hy => ⟨_,hy,e.right_inv hu.1⟩
    refine ⟨J,t,G,B,hg,hb,?_⟩
    intro y hy z hz test
    exact (eq y hy).trans ((he _ hy.2 _ hz.2 test).trans (eq z hz).symm)
  refine ⟨Unit,inferInstance,fun _ _ => 0,(e '' A)ᶜ,fun _ => analyticAt_const,
    hc.isClosed.isOpen_compl.mem_nhds hv,?_⟩
  exact fun _ hy _ hz _ => iff_of_false hy hz

/-- A closed embedding of the compact piece into the chart model. All
closed semianalytic markings restrict to compact semianalytic sets there. -/
def Models (C : X → Chart X) (A : Set X) (n : ℕ) (f : A → H n) : Prop :=
  IsClosedEmbedding f ∧ CompactSemianalytic (range f) ∧
    ∀ B : Set X, IsClosed B → Semianalytic C B →
      CompactSemianalytic (f '' (Subtype.val ⁻¹' B))

theorem model_in_chart (ha : RealAtlas C n) (h : Semianalytic C A)
    (hk : IsCompact A) {p : X} (hp : A ⊆ (C p).e.source) :
    ∃ f : A → H n, Models C A n f := by
  suffices hh : ∃ f : A → H (C p).dim, Models C A (C p).dim f by
    rw [ha.1 p] at hh
    exact hh
  let e := (C p).e
  let f : A → H (C p).dim := fun x => e x.val
  let _ := isCompact_iff_compactSpace.mp hk
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (e.continuousOn.mono hp)
  have hi : Function.Injective f := fun x y eq => Subtype.ext (e.injOn (hp x.property) (hp y.property) eq)
  refine ⟨f,hf.isClosedEmbedding hi,?_,?_⟩
  · have eq : range f = e '' A := by
      ext v
      exact ⟨fun ⟨x,he⟩ => ⟨_,x.property,he⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
    rw [eq]
    exact h.chart_image ha hk hp
  intro B hc hs
  have eq : f '' (Subtype.val ⁻¹' B) = e '' (A ∩ B) := by
    ext v
    exact ⟨fun ⟨x,hx,he⟩ => ⟨_,⟨x.property,hx⟩,he⟩,
      fun ⟨x,hx,he⟩ => ⟨⟨x,hx.1⟩,hx.2,he⟩⟩
  rw [eq]
  exact (h.inter hs).chart_image ha (hk.inter_right hc) (inter_subset_left.trans hp)

theorem CompactPieces.models {K : J → Set X} {M : Set X} {O : X → Set X}
    (h : CompactPieces C O K M) (ha : RealAtlas C n) :
    ∃ f : ∀ j, K j → H n, ∀ j, Models C (K j) n (f j) := by
  choose p hp using h.chart
  exact Classical.skolem.mp (fun j => model_in_chart ha (h.piece j) (h.compact j) (hp j))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
