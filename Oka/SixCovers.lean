module

public import Oka.BlockModels

/-! Four nested covers for compact approximation, and two outer covers to
choose generators and then the scalar equations for relations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Blocks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cech Montel
open Compact (Inside scalar ev_scalar)
open scoped Pointwise
variable {X I : Type} [TopologicalSpace X] {A : Functions X} {l : List I}
variable {M : SheafOfModules.{0} A.R}
variable {Ω Λ Γ Δ : I → Opens X} {n q : ℕ}
variable (sm : Smooth A)
variable {P Q : Layout l}
variable {Ξ Ψ : I → Opens X}
open Form
variable [LocallyCompactSpace X]

structure Six (A : Functions X) (Z : Set X) where
  I : Type
  l : List I
  Δ : I → Opens X
  Λ : I → Opens X
  Ω : I → Opens X
  Γ : I → Opens X
  Ξ : I → Opens X
  Ψ : I → Opens X
  a : Step Δ Λ
  b : Step Λ Ω
  d : Step Ω Γ
  e : Step Γ Ξ
  f : Step Ξ Ψ
  cover : Z ⊆ (l.toFinset.sup Δ : Opens X)
  sD : SteinFamily A Δ
  sL : SteinFamily A Λ
  sG : SteinFamily A Γ
  sX : SteinFamily A Ξ
  sP : SteinFamily A Ψ

omit [LocallyCompactSpace X] in
theorem Six.mid {Z : Set X} (C : Six A Z) (hc : Supports M (C.l.toFinset.sup C.Δ)) :
    Supports M (C.l.toFinset.sup C.Λ) :=
  hc.mono (Finset.sup_le fun i hi => (C.a.le i).trans (Finset.le_sup hi))

theorem six [T2Space X] [SecondCountableTopology X] (a : Atlas A) {Z : Set X} (hz : IsCompact Z) :
    Nonempty (Six A Z) := by
  have step (p : X) (U : Opens X) (hp : p ∈ U) :
      ∃ V : Opens X, p ∈ V ∧ SteinOpen A V ∧ IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ U := by
    obtain ⟨K,hK,hi,hk⟩ := exists_compact_subset U.isOpen hp
    obtain ⟨S,i,hs,he⟩ := a p ⟨interior K,isOpen_interior⟩ hi
    have h : closure (S : Set X) ⊆ K :=
      closure_minimal (fun _ hx => interior_subset (i hx)) hK.isClosed
    exact ⟨S,hs,he,hK.of_isClosed_subset isClosed_closure h,h.trans hk⟩
  choose P hp sp _ _ using fun p : X => step p ⊤ trivial
  choose S hs ss rf f using fun p => step p (P p) (hp p)
  choose G hg sg rj j using fun p => step p (S p) (hs p)
  choose W hw _ rd d using fun p => step p (G p) (hg p)
  choose L hl sl rb b using fun p => step p (W p) (hw p)
  choose D hd sd re e using fun p => step p (L p) (hl p)
  obtain ⟨s,he⟩ := hz.elim_finite_subcover (fun p => (D p : Set X))
    (fun p => (D p).isOpen) (fun p _ => mem_iUnion.mpr ⟨p,hd p⟩)
  refine ⟨⟨X,s.toList,D,L,W,G,S,P,⟨e,re⟩,⟨b,rb⟩,⟨d,rd⟩,⟨j,rj⟩,⟨f,rf⟩,?_,sd,sl,sg,ss,sp⟩⟩
  rw [Finset.toList_toFinset]
  intro p hzp
  obtain ⟨x,hx,hpx⟩ := mem_iUnion₂.mp (he hzp)
  exact (show D x ≤ s.sup D from Finset.le_sup hx) hpx

theorem leray [T2Space X] [SecondCountableTopology X] (h : Coherent A.R M)
    (s : SteinFamily A Ω) : Leray M Ω ⊤ l := fun t => (stein s t).acyclic h

end Oka.Grauert.Blocks
