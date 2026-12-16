module

public import Oka.CompactCocycles
public import Oka.GrauertRelative

/-! Nested Leray covers on compact analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Compact
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X]
variable {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
open Stein Cech Montel
variable {A : Functions X} {q : ℕ}
variable {T : Type} [TopologicalSpace T]
variable (sm : Smooth A)
open scoped Pointwise

variable {Γ : I → Opens X} [CompactSpace X]


structure Nested (A : Functions X) where
  I : Type
  l : List I
  Δ : I → Opens X
  Λ : I → Opens X
  Ω : I → Opens X
  Γ : I → Opens X
  a : Inside Δ Λ
  b : Inside Λ Ω
  d : Inside Ω Γ
  cover : ⊤ ≤ l.toFinset.sup Δ
  small : Leray (O A) Λ ⊤ l
  large : Leray (O A) Γ ⊤ l

omit [CompactSpace X] in
theorem Nested.mid (C : Nested A) : ⊤ ≤ C.l.toFinset.sup C.Λ :=
  C.cover.trans (Finset.sup_le fun i hi => (C.a.le i).trans (Finset.le_sup hi))

theorem nested [T2Space X] [SecondCountableTopology X] (a : Atlas A) :
    Nonempty (Nested A) := by
  have step (p : X) (U : Opens X) (hp : p ∈ U) :
      ∃ V : Opens X, p ∈ V ∧ SteinOpen A V ∧ closure (V : Set X) ⊆ U := by
    obtain ⟨K,hK,hi,hk⟩ := exists_compact_subset U.isOpen hp
    obtain ⟨S,i,hs,he⟩ := a p ⟨interior K,isOpen_interior⟩ hi
    exact ⟨S,hs,he,(closure_minimal (fun _ hx => interior_subset (i hx)) hK.isClosed).trans hk⟩
  choose G hg sg _ using fun p : X => step p ⊤ trivial
  choose W hw _ d using fun p => step p (G p) (hg p)
  choose L hl sl b using fun p => step p (W p) (hw p)
  choose D hd _ e using fun p => step p (L p) (hl p)
  obtain ⟨s,he⟩ := isCompact_univ.elim_finite_subcover (fun p => (D p : Set X))
    (fun p => (D p).isOpen) (fun p _ => mem_iUnion.mpr ⟨p,hd p⟩)
  have ac (F : X → Opens X) (hF : ∀ i, SteinOpen A (F i)) : Leray (O A) F ⊤ s.toList := by
    apply Leray.of_intersections
    intro t _ ht
    rw [top_inf_eq]
    exact (finite_stein _ hF t ht).acyclic a.coherent
  refine ⟨⟨X,s.toList,D,L,W,G,e,b,d,?_,ac _ sl,ac _ sg⟩⟩
  rw [Finset.toList_toFinset]
  intro p _
  obtain ⟨x,hx,hpx⟩ := mem_iUnion₂.mp (he (mem_univ p))
  exact (show D x ≤ s.sup D from Finset.le_sup hx) hpx

end Oka.Grauert.Compact
