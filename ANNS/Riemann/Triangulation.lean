module

public import ANNS.Riemann.CommonSubdivision
public import ANNS.Riemann.HalfEdges
public import ANNS.Riemann.DiscCone
public import ANNS.Riemann.ConeLabels

/-! # Triangulation of a compact Riemann surface

Choose the midpoint and the parametrization of each boundary arc once, on
the surface itself. Cone its two halves in every incident closed disc.
The three vertex types are the face, the whole edge, and the marked endpoint.
This subdivision separates different arcs even when they share both endpoints.
-/

public section
open Set ANNS.SimplicialStars
open scoped Manifold ContDiff

namespace ANNS.Riemann

open ConeTriangle

/-- A finite regular open cover by embedded disc interiors, with finite
triple incidence, determines a genuine locally finite triangulation. -/
theorem DiscTiling.triangulable {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set (Set X)} (h : DiscTiling U) : Triangulable X := by
  classical
  obtain ⟨M,B,hM,hB,hm⟩ := h.common_subdivision
  let F := ⋃ V ∈ U, B V
  have hf : F.Finite := h.finite.biUnion fun V hv => (hB V hv).finite
  have edges : EdgeFamily M F := by
    refine ⟨?_,hm⟩
    intro L hL
    obtain ⟨V,hv,hl⟩ := mem_iUnion₂.mp hL
    exact (hB V hv).arc L hl
  let _ : Finite U := finite_coe_iff.mpr h.finite
  let _ : Finite M := finite_coe_iff.mpr hM
  let _ : Finite F := finite_coe_iff.mpr hf
  let I := fun V : U => { L : F // L.val ∈ B V.val } × Bool
  let P := Σ V : U, I V
  let _ : ∀ V : U, Finite (I V) := fun V => by unfold I; infer_instance
  let _ : Finite P := by unfold P; infer_instance
  let path := fun (V : U) (p : I V) => edges.half p.1.val p.2
  have onEdge (V : U) (p : I V) (t : unitInterval) : path V p t ∈ frontier V.val :=
    (hB _ V.property).edge_subset_frontier p.1.property (edges.half_mem p.1.val p.2 t)
  have onCover (V : U) (x : X) (hx : x ∈ frontier V.val) : ∃ p t, path V p t = x := by
    rw [← (hB _ V.property).cover] at hx
    obtain ⟨L,hL,hx⟩ := hx
    let l : F := ⟨L,mem_iUnion₂.mpr ⟨V.val,V.property,hL⟩⟩
    obtain ⟨b,t,ht⟩ := edges.half_cover l x hx
    exact ⟨(⟨l,hL⟩,b),t,ht⟩
  let disk := fun V : U => h.disc V.val V.property
  let v := fun p : P => labels p.1 p.2.1.val (edges.tip p.2.1.val p.2.2)
  let map := fun p : P => (disk p.1).discCone (path p.1 p.2) (onEdge p.1 p.2)
  refine triangulable_of_commonSimplex v map ?_ ?_ ?_
  · intro p
    exact (disk p.1).continuous_discCone _ _ (edges.half_continuous _ _)
  · intro x
    obtain ⟨V,hV,hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ V ∈ U, closure V by rw [h.cover]; trivial)
    let D : U := ⟨V,hV⟩
    obtain ⟨i,w,hw⟩ := (disk D).discCone_cover (path D) (onEdge D) (onCover D) x hx
    exact ⟨⟨D,i⟩,w,hw⟩
  · intro p q w z
    unfold map v
    rw [h.toRegularOpenCover.discCone_eq_iff p.1.property q.1.property,
      panelCoords_labels_eq_iff]
    simp only [path,edges.half_eq_iff,Subtype.val_inj]

/-- Every compact Hausdorff Riemann surface admits a triangulation in
the sense of ANNS Chapter I. Neither connectedness nor an external
triangulation or classification theorem is required. -/
theorem compact_riemann_triangulable
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] :
    ANNS.SimplicialStars.Triangulable Y := by
  obtain ⟨U,h⟩ := compact_riemann_disc_tiling Y
  exact h.triangulable

end ANNS.Riemann
