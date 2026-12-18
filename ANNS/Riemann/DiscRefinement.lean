module

public import ANNS.Riemann.VisibleArcs
public import ANNS.Riemann.PlaneJunctions
public import ANNS.Riemann.TransportDisc
public import ANNS.Riemann.DiscIncidence

/-! # Finite decompositions by closed topological discs

First lift the plane tiling inside one coordinate chart. The three possible
sources of triple points are three tiles in one panel, two tiles meeting
the edge of their panel, and intersections of different coordinate circles.
-/

@[expose] public section
noncomputable section
open Set
open scoped Manifold ContDiff

namespace ANNS.Riemann

/-- A finite disc refinement of a region with controlled incidence at its edge. -/
structure DiscRefinement {X : Type*} [TopologicalSpace X] (O : Set X) (B : Set (Set X)) : Prop where
  finite : B.Finite
  domain : ∀ V ∈ B, IsDiscDomain V
  subset : ∀ V ∈ B, V ⊆ O
  disjoint : B.Pairwise Disjoint
  cover : (⋃ V ∈ B, closure V) = closure O
  edge : ∀ V ∈ B, ∀ W ∈ B, V ≠ W → (closure V ∩ closure W ∩ frontier (closure O)).Finite
  triple : ∀ V ∈ B, ∀ W ∈ B, ∀ Z ∈ B, V ≠ W → V ≠ Z → W ≠ Z →
    (closure V ∩ closure W ∩ closure Z).Finite

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

theorem Drawing.disc_refinement {S U : Set (ℝ × ℝ)} (d : Drawing S)
    (ho : IsOpen U) (hc : IsCompact (closure U)) (hf : frontier U ⊆ S)
    (e : OpenPartialHomeomorph Y (ℝ × ℝ)) (ht : closure U ⊆ e.target) :
    DiscRefinement (e.symm '' U) ((fun V => e.symm '' V) '' d.tiles U) := by
  have target {V : Set (ℝ × ℝ)} (hV : V ∈ d.tiles U) : closure V ⊆ e.target :=
    (closure_mono (d.tile_subset hV)).trans ht
  have hU : closure (e.symm '' U) = e.symm '' closure U := by
    have hg := e.symm.continuousOn.mono ht
    exact Subset.antisymm (closure_minimal (image_mono subset_closure)
      (hc.image_of_continuousOn hg).isClosed) hg.image_closure
  have hc' {V : Set (ℝ × ℝ)} (hV : V ∈ d.tiles U) :
      closure (e.symm '' V) = e.symm '' closure V :=
    (d.tile_disc_domain hV).closure_symm_image e (target hV)
  refine ⟨(d.finite_tiles U).image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨V,hV,rfl⟩
    exact (d.tile_disc_domain hV).symm_image e (target hV)
  · rintro _ ⟨V,hV,rfl⟩
    exact image_mono (d.tile_subset hV)
  · rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ hne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy := e.symm.injOn (target hW (subset_closure hy)) (target hV (subset_closure hx)) he
    exact disjoint_left.mp (d.tiles_disjoint hV hW (fun hh => hne (congrArg (fun K => e.symm '' K) hh))) hx
      (hxy ▸ hy)
  · rw [hU, ← d.union_closure_tiles ho hc hf]
    ext y
    constructor
    · intro hy
      obtain ⟨_,⟨V,hV,rfl⟩,hy⟩ := mem_iUnion₂.mp hy
      rw [hc' hV] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨x,mem_iUnion₂.mpr ⟨V,hV,hx⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨V,hV,hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨_,⟨V,hV,rfl⟩,by rw [hc' hV]; exact ⟨x,hx,rfl⟩⟩
  · rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ hne
    rw [hc' hV, hc' hW, hU]
    apply ((d.finite_boundary_pair hf hV hW (fun he => hne (congrArg (fun K => e.symm '' K) he))).image e.symm).subset
    rintro _ ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩,hbd⟩
    have hxy := e.symm.injOn (target hW hy) (target hV hx) he
    subst y
    refine ⟨x, ⟨⟨hx,hy⟩,subset_closure (closure_mono (d.tile_subset hV) hx), ?_⟩,rfl⟩
    intro hin
    exact hbd.2 (interior_maximal (image_mono interior_subset)
      (e.isOpen_image_symm_of_subset_target isOpen_interior
        (interior_subset.trans ht)) (mem_image_of_mem _ hin))
  · rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ _ ⟨Z,hZ,rfl⟩ hvw hvz hwz
    rw [hc' hV, hc' hW, hc' hZ]
    apply ((d.finite_triple hV hW hZ (fun he => hvw (congrArg (fun K => e.symm '' K) he))
      (fun he => hvz (congrArg (fun K => e.symm '' K) he)) (fun he => hwz (congrArg (fun K => e.symm '' K) he))).image e.symm).subset
    rintro _ ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩,⟨z,hz,he'⟩⟩
    have hxy := e.symm.injOn (target hW hy) (target hV hx) he
    have hxz := e.symm.injOn (target hZ hz) (target hV hx) he'
    subst y
    subst z
    exact ⟨x,⟨⟨hx,hy⟩,hz⟩,rfl⟩

namespace DiscAtlas
variable [ChartedSpace ℂ Y] (A : DiscAtlas Y) {s : Fin A.size → ℝ} {P : Set Y}

theorem piece_refinement [IsManifold 𝓘(ℂ) ∞ Y]
    (hr : RegularBoundaryFamily A s P DiscChart.RegularCrossing) (i : Fin A.size) :
    ∃ B, DiscRefinement (A.piece s i) B := by
  obtain ⟨k,⟨d⟩⟩ := A.boundary_drawing hr i
  have hs := hr.admissible
  let e := (A.patch i).chart.transHomeomorph (shear k)
  have ht : closure (A.planePiece s i k) ⊆ e.target := by
    rw [A.closure_planePiece hs i k]
    exact A.planePanel_subset_target hs i k
  have hc : IsCompact (closure (A.planePiece s i k)) := by
    rw [A.closure_planePiece hs i k]
    exact A.isCompact_planePanel hs i k
  have h := d.disc_refinement (A.isOpen_planePiece hs i k) hc
    (A.frontier_planePiece_subset hs i k) e ht
  rw [← A.symm_image_planePiece hs i k]
  exact ⟨_,h⟩

end DiscAtlas
end ANNS.Riemann
