module

public import Oka.AnalyticSetsTrace

/-! Maximal irreducible analytic subsets. No choice of a local branch is needed. Every irreducible piece meeting this neighbourhood lies in one of a fixed finite family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {G P : Set (Set Y)}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)

variable (a : AnalyticSubset B E)
include b a

theorem local_trace (p : Y) :
    ∃ (U : Opens Y) (G : Set (Set Y)), p ∈ U ∧ G.Finite ∧ G ⊆ parts B E ∧
      ∀ Z ∈ parts B E, (Z ∩ (U : Set Y)).Nonempty → ∃ L ∈ G, Z ⊆ L := by
  obtain ⟨K,k,hp,_⟩ := exists_compact_subset isOpen_univ (mem_univ p)
  obtain ⟨G,g,i,e⟩ := trace b a k
  have t : ∀ Z ∈ G, AnalyticSubset B Z := fun _ h => (i h).1
  refine ⟨⟨interior K,isOpen_interior⟩,G,hp,g,i,?_⟩
  rintro Z ⟨u,r,l⟩ ⟨x,hx,hK⟩
  apply r.finite g t
  apply r.identity b u (finite_union g t) hx
  exact (eventually_mem_set.mpr (isOpen_interior.mem_nhds hK)).mono fun _ hy h =>
    e ⟨l h,interior_subset hy⟩

theorem bigger (h : Z ∈ parts B E) : ∃ L ∈ components B E, Z ⊆ L := by
  obtain ⟨p,hp⟩ := h.2.1.1
  obtain ⟨U,G,u,g,i,e⟩ := local_trace b a p
  obtain ⟨L,l,k⟩ := e Z h ⟨p,hp,u⟩
  have m : {F ∈ G | Z ⊆ F}.Finite := g.subset fun _ j => j.1
  obtain ⟨W,⟨w,r⟩,t⟩ := m.exists_maximal ⟨L,l,k⟩
  refine ⟨W,⟨i w,?_⟩,r⟩
  intro F f j
  have o : Z ⊆ F := r.trans j
  obtain ⟨T,s,d⟩ := e F f ⟨p,o hp,u⟩
  exact d.trans (t ⟨s,o.trans d⟩ (le_trans j d))

theorem cover : ⋃₀ components B E = E := by
  refine Set.Subset.antisymm (sUnion_subset fun Z h => h.1.2.2) ?_
  intro p hp
  have r : Irreducible B {p} := by
    refine ⟨singleton_nonempty _,fun Z L _ _ i => ?_⟩
    exact (i (mem_singleton p)).imp singleton_subset_iff.mpr singleton_subset_iff.mpr
  obtain ⟨Z,h,i⟩ := bigger b a
    (show {p} ∈ parts B E from ⟨b.analytic_finite (finite_singleton p),r,singleton_subset_iff.mpr hp⟩)
  exact mem_sUnion.mpr ⟨Z,h,i (mem_singleton p)⟩
end Oka.Grauert.AnalyticSets
