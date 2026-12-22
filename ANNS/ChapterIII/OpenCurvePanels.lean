module

public import ANNS.ChapterIII.DiscShellEdges
public import ANNS.ChapterIII.StellarPanels

/-! # Triangulating noncompact Riemann surfaces in prescribed neighborhoods

Parametrize each common edge just once. The two half-edges are coned to
the center in each incident closed disc. Finiteness of the subdivision
of a single disc together with local finiteness of the disc tiling gives
a locally finite triangulation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology ANNS.SimplicialStars ANNS.Riemann
open scoped Classical Manifold ContDiff
namespace ANNS.ChapterIII.Triangulations.OpenCurve

variable {X : Type} [TopologicalSpace X] {V : X → Set X} {U : Set (Set X)} {A B : Set X}


open ConeTriangle CWBridge PanelGluing

def Subordinate {ι : Type} (T : Triangulation X ι) (V : X → Set X) : Prop :=
  ∀ s : T.complex.faces, ∃ x, patch T s.val ⊆ V x

theorem join [T2Space X] {ι P : Type} (v : P → (Fin 3 ↪ ι)) (f : P → Triangle → X)
    (hf : ∀ p, Continuous (f p)) (hl : LocallyFinite (fun p => range (f p)))
    (hs : ∀ p, ∃ x, range (f p) ⊆ V x) (hcover : ∀ x, ∃ p a, f p a = x)
    (he : ∀ p q a b, f p a = f q b ↔ panelCoords (v p) a = panelCoords (v q) b) :
    ∃ T : Triangulation X ι, Subordinate T V := by
  let : CompactSpace Triangle := isCompact_iff_compactSpace.mp (isCompact_closedFace _)
  obtain ⟨T,ht,hp⟩ := assemble (D := fun _ : P => Triangle)
    (fun p => Finset.univ.map (v p)) (fun p => panelCoords (v p))
    (fun p => continuous_panelCoords (v p)) (fun p => range_panelCoords (v p))
    f hf hl hcover he
  refine ⟨T,?_⟩
  intro s
  have hm := (congrArg (fun K : PreAbstractSimplicialComplex ι => s.val ∈ K.faces) ht).mp s.property
  obtain ⟨p,hsub⟩ := hm.2
  obtain ⟨x,hx⟩ := hs p
  refine ⟨x,?_⟩
  intro y hy
  have h := closedFace_mono hsub hy
  rw [← range_panelCoords] at h
  obtain ⟨a,ha⟩ := h
  exact hx ⟨a,T.homeomorph.injective (Subtype.ext ((hp p a).trans ha))⟩

namespace Tiling
variable (D : Tiling V U)

include D in
theorem same_sector (ha : A ∈ U) (hb : B ∈ U) (hA : IsDiscDomain A) (hB : IsDiscDomain B)
    (γ δ : unitInterval → X) (hγ : ∀ t, γ t ∈ frontier A) (hδ : ∀ t, δ t ∈ frontier B)
    (w z : Triangle) :
    hA.discCone γ hγ w = hB.discCone δ hδ z ↔
      radius w = radius z ∧ (radius w ≠ 1 → A = B) ∧
      (radius w ≠ 0 → γ (angle w) = δ (angle z)) := by
  by_cases h : A = B
  · subst B
    simpa only [imp_true_iff,true_and] using hA.discCone_eq_iff γ hγ δ hδ w z
  constructor
  · intro he
    have hm : hA.discCone γ hγ w ∈ frontier A ∩ frontier B := by
      rw [← D.meet ha hb h]
      exact ⟨hA.discCone_mem_closure γ hγ w,he.symm ▸ hB.discCone_mem_closure δ hδ z⟩
    have hw := (hA.discCone_mem_frontier_iff γ hγ w).mp hm.1
    have hz := (hB.discCone_mem_frontier_iff δ hδ z).mp (he ▸ hm.2)
    rw [hA.discCone_rim γ hγ w hw,hB.discCone_rim δ hδ z hz] at he
    exact ⟨hw.trans hz.symm,fun hn => (hn hw).elim,fun _ => he⟩
  rintro ⟨hr,hab,he⟩
  have hw : radius w = 1 := by_contra fun hn => h (hab hn)
  rw [hA.discCone_rim γ hγ w hw,hB.discCone_rim δ hδ z (hr.symm.trans hw)]
  exact he (hw ▸ one_ne_zero)

include D in
theorem triangulate [T2Space X] : ∃ ι : Type, ∃ T : Triangulation X ι, Subordinate T V := by
  obtain ⟨M,E,hM,hE⟩ := D.boundary_partitions
  let F := ⋃ A ∈ U, E A
  have edges : EdgeFamily M F := D.edges hM hE
  let I := fun A : U => { L : F // L.val ∈ E A.val } × Bool
  let P := Σ A : U, I A
  let : ∀ A, Finite (I A) := fun A => by
    let := (hE _ A.property).finite.to_subtype
    have : Finite { L : F // L.val ∈ E A.val } := Finite.of_injective
      (fun L => (⟨L.val.val,L.property⟩ : ↥(E A.val)))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun J : ↥(E A.val) => J.val) e)))
    unfold I
    infer_instance
  let path := fun (A : U) (p : I A) => edges.half p.1.val p.2
  have onEdge (A : U) (p : I A) (t : unitInterval) : path A p t ∈ frontier A.val :=
    (hE _ A.property).edge_subset_frontier p.1.property (edges.half_mem p.1.val p.2 t)
  have onCover (A : U) (x : X) (hx : x ∈ frontier A.val) : ∃ p t, path A p t = x := by
    rw [← (hE _ A.property).cover] at hx
    obtain ⟨L,hL,hx⟩ := hx
    let l : F := ⟨L,mem_iUnion₂.mpr ⟨A.val,A.property,hL⟩⟩
    obtain ⟨b,t,ht⟩ := edges.half_cover l x hx
    exact ⟨(⟨l,hL⟩,b),t,ht⟩
  let d := fun A : U => D.disc A.val A.property
  let v := fun p : P => labels p.1 p.2.1.val (edges.tip p.2.1.val p.2.2)
  let f := fun p : P => (d p.1).discCone (path p.1 p.2) (onEdge p.1 p.2)
  have hsub (p : P) : range (f p) ⊆ closure p.1.val :=
    range_subset_iff.mpr ((d p.1).discCone_mem_closure _ _)
  refine ⟨_,join v f ?_ ?_ ?_ ?_ ?_⟩
  · exact fun p => (d p.1).continuous_discCone _ _ (edges.half_continuous _ _)
  · exact finite_over (J := I) D.finite_near hsub
  · intro p
    obtain ⟨x,hx⟩ := D.small _ p.1.property
    exact ⟨x,(hsub p).trans hx⟩
  · intro x
    obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp (D.cover.ge (mem_univ x))
    let C : U := ⟨A,hA⟩
    obtain ⟨i,w,hw⟩ := (d C).discCone_cover (path C) (onEdge C) (onCover C) x hx
    exact ⟨⟨C,i⟩,w,hw⟩
  · intro p q w z
    unfold f v
    rw [D.same_sector p.1.property q.1.property,panelCoords_labels_eq_iff]
    simp only [path,edges.half_eq_iff,Subtype.val_inj]

end Tiling
end ANNS.ChapterIII.Triangulations.OpenCurve
