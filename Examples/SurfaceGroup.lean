import ANNS.ChapterI.SurfaceTopology

/-! ANNS v1.2, I.7.7 and §8.4. -/

open ANNS.AlgebraicTopology ANNS.AlgebraicTopology.Cell
open scoped ContinuousMap
noncomputable section

example (n : ℕ) : Pi1 (Torus n) (fun _ ↦ 1) ≃* TorusDeck n :=
  torusDeckWinding n

example (g : ℕ) : Surface.GroupOf g ≃*
    Pi1 (Surface.Model g) (Surface.origin g) := Surface.fundamental g

example {X : Type*} [TopologicalSpace X] {g : ℕ} (h : X ≃ₕ Surface.Model g) (x : X) :
    Pi1 X x ≃* PresentedGroup {Surface.relation g} := Surface.example_I_7_7 g h x

example {g : ℕ} {G : Type*} [Group G] (k : Surface.Handle g → G)
    (h : ((List.finRange g).map fun i ↦ Surface.comm (k (i,false)) (k (i,true))).prod = 1) :
    ∃! φ : Pi1 (Surface.Model g) (Surface.origin g) →* G,∀ i,
      φ (Rose.generator (Surface.boundary g) i) = k i :=
  Surface.assignment k h

example {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Surface.Model 0) (x : X) :
    Subsingleton (Pi1 X x) := Surface.genus_zero e x

example (g : ℕ) (x : Quotient (Surface.polygonSetoid g)) :
    Pi1 (Quotient (Surface.polygonSetoid g)) x ≃* Surface.GroupOf g :=
  Surface.polygon_group g x

example {X : Type*} [TopologicalSpace X] [T2Space X] (g : ℕ) (q : C(Disk,X))
    (hq : Function.Surjective q)
    (he : ∀ z w,q z = q w ↔ Surface.Identified g z w) (x : X) :
    Pi1 X x ≃* PresentedGroup {Surface.relation g} :=
  Surface.group_of_polygon g q hq he x
