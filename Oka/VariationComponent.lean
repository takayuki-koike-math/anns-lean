module

public import Oka.VariationManifold

/-! A holomorphic map is locally constant at a point iff it collapses the entire connected component through that point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule Flatness AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))
variable [T2Space X] [T2Space Y] [SecondCountableTopology D]

include g

theorem constant_component (x : D) (v : ∀ᶠ y in 𝓝 x, f y = f x) :
    ∀ y ∈ connectedComponent x, f y = f x := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  have e := clopen (manifold_atlas D) (domain_at (Fin d → ℂ) D)
    (analytic_fibre (manifoldMap g) (manifold_atlas U) (f x))
  exact fun y hy => interior_subset (e.connectedComponent_subset
    (x := x) (mem_interior_iff_mem_nhds.mpr v) hy)

theorem component_iff (x : D) :
    NonconstantAt f x ↔ ∃ y ∈ connectedComponent x, f y ≠ f x := by
  let _ := ChartedSpace.locallyConnectedSpace (Fin d → ℂ) D
  constructor
  · intro e
    by_contra! h
    exact e (mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (fun y hy => h y hy))
  · rintro ⟨y,hy,h⟩ k
    exact h (constant_component g x k y hy)

theorem same_component {x y : D} (hy : y ∈ connectedComponent x) :
    NonconstantAt f x ↔ NonconstantAt f y := by
  rw [component_iff g, component_iff g, connectedComponent_eq hy]
  by_cases e : f x = f y
  · rw [e]
  · exact iff_of_true ⟨y,mem_connectedComponent,Ne.symm e⟩
      ⟨x,connectedComponent_eq_iff_mem.mp (connectedComponent_eq hy),e⟩

theorem clopen_nonconstant : IsClopen {x | NonconstantAt f x} := by
  let _ := ChartedSpace.locallyConnectedSpace (Fin d → ℂ) D
  constructor
  · apply isOpen_compl_iff.mp
    exact isOpen_iff_mem_nhds.mpr fun x hx =>
      mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        (fun _ hy t => hx ((same_component g hy).mpr t))
  · exact isOpen_iff_mem_nhds.mpr fun x hx =>
      mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        (fun _ hy => (same_component g hy).mp hx)

theorem everywhere [PreconnectedSpace D] (v : ∃ y z, f y ≠ f z) (x : D) :
    NonconstantAt f x := by
  obtain ⟨y,z,h⟩ := v
  intro k
  have t : ∀ y, f y = f x := fun y => constant_component g x k y
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _)
  exact h ((t y).trans (t z).symm)
end Oka.Grauert.Variation
