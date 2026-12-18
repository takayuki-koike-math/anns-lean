module

public import Oka.DimensionVanishingSeparation

/-! Finite intersections of the chosen windows give a neighborhood basis along the compact support. -/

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

theorem mem_inf {ι : Type} (s : Finset ι) (Ω : ι → Opens X) (x : X) :
    x ∈ s.inf Ω ↔ ∀ i ∈ s, x ∈ Ω i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert,Finset.forall_mem_insert,← ih]
    rfl

theorem windows [T2Space X] [RegularSpace X] (h : IsCompact C)
    (c : ContinuousOn t C) (f : DiscreteFibres C t) (l : IsCompact K)
    (v : K ⊆ V) (u : K ⊆ U) :
    ∃ (s : Finset ↥(C \ U)) (Ω : ↥(C \ U) → Opens X), (∀ i, Window V C t (Ω i)) ∧
      K ⊆ (V ⊓ s.inf Ω : Opens X) ∧ (↑(V ⊓ s.inf Ω : Opens X) ∩ C) ⊆ U := by
  let I := ↥(C \ U)
  have ex (x : I) : ∃ W O : Opens X, Window V C t W ∧ K ⊆ W ∧ x.val ∈ O ∧
      ∀ y ∈ O, y ∈ C → y ∉ W := by
    obtain ⟨F,p,g,d⟩ := small_piece h c f l x.property.1 (fun i => x.property.2 (u i))
    obtain ⟨O,b,m,r⟩ := mem_nhdsWithin.mp g
    exact ⟨outside V p.1,⟨O,b⟩,⟨F,p,rfl⟩,fun _ i => ⟨v i,Set.disjoint_left.mp d i⟩,
      m,fun _ j k hW => hW.2 (r ⟨j,k⟩)⟩
  choose Ω O a b g d using ex
  obtain ⟨s,e⟩ := (h.diff U.isOpen).elim_finite_subcover
    (fun i => (O i : Set X)) (fun i => (O i).isOpen)
    (fun x i => mem_iUnion.mpr ⟨⟨x,i⟩,g _⟩)
  refine ⟨s,Ω,a,fun x i => ⟨v i,(mem_inf s Ω x).mpr (fun j _ => b j i)⟩,?_⟩
  rintro x ⟨⟨_,i⟩,j⟩
  by_contra z
  obtain ⟨y,hy⟩ := mem_iUnion.mp (e ⟨j,z⟩)
  obtain ⟨k,hy⟩ := mem_iUnion.mp hy
  exact d y x hy j ((mem_inf s Ω x).mp i y k)
end Oka.Grauert.DimensionVanishing
