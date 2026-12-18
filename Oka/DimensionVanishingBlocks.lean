module

public import Oka.DimensionVanishingFinite

/-! Closed pieces of inverse images of closed coordinate boxes, and stability under intersections. -/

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

def block (C : Set X) (t : X → Fin k → ℂ) (D : Fin k → Set ℂ) : Set X :=
  {x | x ∈ C ∧ ∀ i, t x i ∈ D i}

def Piece (C : Set X) (t : X → Fin k → ℂ) (F : Set X) : Prop :=
  IsClosed F ∧ ∃ (G : Set X) (D : Fin k → Set ℂ), IsClosed G ∧ Disjoint F G ∧
    (∀ i, IsClosed (D i)) ∧ block C t D = F ∪ G

omit [TopologicalSpace X] in
theorem block_inter (C : Set X) (t : X → Fin k → ℂ) (D B : Fin k → Set ℂ) :
    block C t (fun i => D i ∩ B i) = block C t D ∩ block C t B := by
  ext x
  simp only [block,mem_ofPred_eq,mem_inter_iff,forall_and]
  tauto

theorem Piece.inter (e : Piece C t E) (f : Piece C t F) : Piece C t (E ∩ F) := by
  obtain ⟨he,G,D,hg,g,hD,a⟩ := e
  obtain ⟨hf,H,B,hh,h,hB,b⟩ := f
  refine ⟨he.inter hf,(E ∩ H) ∪ (G ∩ (F ∪ H)),fun i => D i ∩ B i,
    (he.inter hh).union (hg.inter (hf.union hh)),?_,fun i => (hD i).inter (hB i),?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨xe,xf⟩ (⟨_,xh⟩|⟨xg,_⟩)
    · exact Set.disjoint_left.mp h xf xh
    · exact Set.disjoint_left.mp g xe xg
  · rw [block_inter,a,b,union_inter_distrib_right,inter_union_distrib_left,union_assoc]

def outside (V : Opens X) {F : Set X} (c : IsClosed F) : Opens X :=
  ⟨V \ F,V.isOpen.sdiff c⟩

def Window (V : Opens X) (C : Set X) (t : X → Fin k → ℂ) (W : Opens X) : Prop :=
  ∃ F : Set X, ∃ h : Piece C t F, W = outside V h.1

theorem Window.union (h : Window V C t U) (g : Window V C t W) : Window V C t (U ⊔ W) := by
  obtain ⟨E,e,rfl⟩ := h
  obtain ⟨F,f,rfl⟩ := g
  refine ⟨E ∩ F,e.inter f,?_⟩
  ext x
  change (x ∈ V ∧ x ∉ E) ∨ (x ∈ V ∧ x ∉ F) ↔ x ∈ V ∧ ¬ (x ∈ E ∧ x ∈ F)
  tauto
end Oka.Grauert.DimensionVanishing
