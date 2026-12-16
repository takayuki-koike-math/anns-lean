module

public import Oka.SteinFactorPresentation

/-! A cover by Stein open sets suffices for a Stein basis. Local embedding and atlas formulations coincide. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


open Stein.Open Locality

theorem chart_inverse {e : X ≃ₜ Y} (c : Chart A B e) : Chart B A e.symm where
  emb := e.symm.isOpenEmbedding
  pull := by
    intro V U h s
    obtain ⟨D,t,d,ht⟩ := c.forward U s
    have i : V ≤ D := by
      intro x hx
      rw [← SetLike.mem_coe,d]
      exact ⟨e.symm x,h hx,e.apply_symm_apply _⟩
    refine ⟨ρ B.R i t,fun y hy => ?_⟩
    let x : U := ⟨e.symm y,hy⟩
    have he : e x = y := e.apply_symm_apply _
    have hd : e x ∈ D := by rw [he]; exact i y.property
    exact (B.res i y t).trans ((congrArg (fun z : D => B.ev z t)
      (Subtype.ext he.symm)).trans (ht x hd).symm)
  forward V t := by
    let U : Opens X := ⟨e ⁻¹' V,V.isOpen.preimage e.continuous⟩
    obtain ⟨s,hs⟩ := c.pull (U := U) (V := V) (fun _ h => h) t
    refine ⟨U,s,?_,fun y hy => ?_⟩
    · ext x
      exact ⟨fun h => ⟨e x,h,e.symm_apply_apply _⟩,by
        rintro ⟨z,hz,rfl⟩
        change e (e.symm z) ∈ V
        rwa [e.apply_symm_apply]⟩
    · exact (congrArg (fun z : V => B.ev z t)
        (Subtype.ext (e.apply_symm_apply y.val).symm)).trans (hs ⟨e.symm y,hy⟩ hy).symm

theorem embeddings_of_cover (h : ∀ p : X, ∃ U : Opens X, p ∈ U ∧ SteinOpen A U) :
    LocalEmbeddings A := by
  intro x
  obtain ⟨U,hu,H⟩ := h x
  let y : U := ⟨x,hu⟩
  obtain ⟨I,fi,s,D,hd,hs⟩ := IsStein.coordinates H y
  let e := Fintype.equivFin I
  let t := s ∘ e.symm
  have ht : (onOpen A U).Coordinates t D :=
    hs.more e (fun i => congrArg s (e.symm_apply_apply i))
  exact ⟨up U D,(up_mem U y).mpr hd,_,_,
    (chart_inverse (nested_chart A U D)).presentation (presentation ht H)⟩

theorem atlas_of_cover [LocallyCompactSpace X]
    (h : ∀ p : X, ∃ U : Opens X, p ∈ U ∧ SteinOpen A U) : Atlas A :=
  (embeddings_of_cover h).atlas

theorem atlas_iff_embeddings [LocallyCompactSpace X] : Atlas A ↔ LocalEmbeddings A := by
  refine ⟨fun a => embeddings_of_cover ?_,LocalEmbeddings.atlas⟩
  intro p
  obtain ⟨U,_,hu,h⟩ := a p ⊤ trivial
  exact ⟨U,hu,h⟩
end Oka.Grauert.SteinFactor
