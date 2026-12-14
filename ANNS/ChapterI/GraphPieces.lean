module

public import ANNS.ChapterI.GraphEnds

/-! # Decomposition into vertices and parametrized open edges
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.CWGraph

open Metric
variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]

abbrev Interval := Ioo (-1 : ℝ) 1
def constant (s : ℝ) : Fin 1 → ℝ := fun _ ↦ s

theorem const_zero (u : Fin 1 → ℝ) : constant (u 0) = u :=
  funext fun i ↦ by fin_cases i; rfl

theorem norm_constant (s : ℝ) : ‖constant s‖ = |s| := by
  simp [Pi.norm_def,constant,Real.norm_eq_abs]

theorem interior_iff (s : ℝ) :
    constant s ∈ ball (0 : Fin 1 → ℝ) 1 ↔ s ∈ Interval := by
  rw [mem_ball,dist_zero_right,norm_constant,abs_lt]
  rfl

theorem closed_iff (s : ℝ) :
    constant s ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ s ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall,dist_zero_right,norm_constant,abs_le]
  rfl

theorem path_mem (e : Edge X) (s : Interval) : path e s ∈ openCell 1 e :=
  ⟨constant s,(interior_iff _).mpr s.property,rfl⟩

theorem vertex_mem (v : Vertex X) : vertex v ∈ openCell 0 v := by
  rw [openCell_zero_eq_singleton]
  exact rfl

theorem path_ne_vertex (e : Edge X) (s : Interval) (v : Vertex X) : path e s ≠ vertex v := by
  intro h
  have he := eq_of_not_disjoint_openCell
    (not_disjoint_iff.mpr ⟨_,path_mem e s,h.symm ▸ vertex_mem v⟩)
  exact one_ne_zero (congrArg Sigma.fst he)

theorem path_unique (e f : Edge X) (s t : Interval) (h : path e s = path f t) :
    e = f ∧ s = t := by
  have he := eq_of_not_disjoint_openCell
    (not_disjoint_iff.mpr ⟨_,path_mem e s,h.symm ▸ path_mem f t⟩)
  obtain rfl := sigma_mk_injective he
  have hi := (Topology.RelCWComplex.map 1 e).injOn
  rw [source_eq] at hi
  exact ⟨rfl,Subtype.ext (congrFun (hi ((interior_iff _).mpr s.property)
    ((interior_iff _).mpr t.property) h) 0)⟩

variable (X) in
abbrev Pieces := Vertex X ⊕ Edge X × Interval

def point : Pieces X → X := Sum.elim vertex (fun p ↦ path p.1 p.2)

theorem point_injective : Injective (point (X := X)) := by
  rintro (v | ⟨e,s⟩) (w | ⟨f,t⟩) h
  · exact congrArg Sum.inl (vertex_injective h)
  · exact (path_ne_vertex f t v h.symm).elim
  · exact (path_ne_vertex e s w h).elim
  · obtain ⟨rfl,rfl⟩ := path_unique e f s t h
    rfl

theorem point_surjective (h : OneDimensional X) : Surjective (point (X := X)) := by
  intro x
  have hx : x ∈ ⋃ n,⋃ i : cell (univ : Set X) n, openCell n i := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ _
  obtain ⟨n,hx'⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  match n with
  | 0 =>
    rw [openCell_zero_eq_singleton] at hi
    exact ⟨.inl i,(mem_singleton_iff.mp hi).symm⟩
  | 1 =>
    obtain ⟨u,hu,rfl⟩ := hi
    have ht := (interior_iff (u 0)).mp (by rwa [const_zero])
    refine ⟨.inr (i,⟨u 0,ht⟩),?_⟩
    exact congrArg (Topology.RelCWComplex.map 1 i) (const_zero u)
  | n+2 => exact ((h _ (by omega)).false i).elim

def decomposition (h : OneDimensional X) : Pieces X ≃ X :=
  Equiv.ofBijective point ⟨point_injective,point_surjective h⟩

end ANNS.CWGraph
