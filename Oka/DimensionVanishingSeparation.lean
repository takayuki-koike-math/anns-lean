module

public import Oka.DimensionVanishingBlocks

/-! A compact set with discrete fibres admits arbitrarily small closed pieces of simultaneous coordinate inequalities. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {k : ℕ} {C K L E F G : Set X}
variable {U V W : Opens X} {t : X → Fin k → ℂ} {D B : Fin k → Set ℂ}

def DiscreteFibres (C : Set X) (t : X → Fin k → ℂ) : Prop :=
  ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ C → t y = t x → y = x

theorem small_piece [T2Space X] [RegularSpace X]
    (h : IsCompact C) (c : ContinuousOn t C) (f : DiscreteFibres C t)
    (l : IsCompact K) {x : X} (hx : x ∈ C) (hn : x ∉ K) :
    ∃ F : Set X, Piece C t F ∧ F ∈ 𝓝[C] x ∧ Disjoint K F := by
  obtain ⟨N,b,d,r⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (l.isClosed.isOpen_compl.mem_nhds hn) (f x hx))
  have u := mem_interior_iff_mem_nhds.mpr b
  let L := C ∩ (N \ interior N)
  have p : IsCompact L := h.inter_right (d.sdiff isOpen_interior)
  have j : L ⊆ C := inter_subset_left
  have ne : t x ∉ t '' L := by
    rintro ⟨y,⟨hy,i,m⟩,e⟩
    exact m (show y ∈ interior N by rwa [(r i).2 hy e])
  have o := (p.image_of_continuousOn (c.mono j)).isClosed.isOpen_compl.mem_nhds ne
  obtain ⟨ε,e,a⟩ := Metric.nhds_basis_closedBall.mem_iff.mp o
  let D := fun i => Metric.closedBall (t x i) ε
  let B := C ∩ t ⁻¹' Metric.closedBall (t x) ε
  have cb : IsClosed B := c.preimage_isClosed_of_isClosed h.isClosed Metric.isClosed_closedBall
  have be : block C t D = B := by
    ext y
    change (y ∈ C ∧ ∀ i, t y i ∈ Metric.closedBall (t x i) ε) ↔
      y ∈ C ∧ t y ∈ Metric.closedBall (t x) ε
    simp only [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg e.le,Pi.sub_apply]
  refine ⟨B ∩ N,⟨cb.inter d,B \ interior N,D,cb.sdiff isOpen_interior,?_,
    fun _ => Metric.isClosed_closedBall,?_⟩,?_,?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro y ⟨⟨yc,ye⟩,yn⟩ ⟨_,z⟩
    exact a ye (show t y ∈ t '' L from ⟨y,⟨yc,yn,z⟩,rfl⟩)
  · rw [be]
    ext y
    by_cases hy : y ∈ interior N
    · exact ⟨fun yy => Or.inl ⟨yy,interior_subset hy⟩,fun yy => yy.elim And.left And.left⟩
    exact ⟨fun yy => Or.inr ⟨yy,hy⟩,fun yy => yy.elim And.left And.left⟩
  · exact inter_mem (inter_mem self_mem_nhdsWithin
      (c x hx (Metric.closedBall_mem_nhds _ e))) (mem_nhdsWithin_of_mem_nhds b)
  · exact Set.disjoint_left.mpr fun _ y z => (r z.2).1 y
end Oka.Grauert.DimensionVanishing
