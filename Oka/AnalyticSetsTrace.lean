module

public import Oka.AnalyticSetsDescent
public import Oka.AnalyticSetsIdentity

/-! Over a compact set, a finite list of globally irreducible analytic subsets already covers the trace. Each is contained in the initial analytic set. -/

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

def parts (B : Functions Y) (E : Set Y) : Set (Set Y) :=
  {Z | AnalyticSubset B Z ∧ Irreducible B Z ∧ Z ⊆ E}

def components (B : Functions Y) (E : Set Y) : Set (Set Y) :=
  {Z | Maximal (· ∈ parts B E) Z}

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem parts_mono {B : Functions Y} (i : E ⊆ L) : parts B E ⊆ parts B L :=
  fun _ h => ⟨h.1,h.2.1,h.2.2.trans i⟩

include b
theorem trace (a : AnalyticSubset B E) (k : IsCompact K) :
    ∃ G : Set (Set Y), G.Finite ∧ G ⊆ parts B E ∧ E ∩ K ⊆ ⋃₀ G := by
  refine AnalyticSets.induction b k
    (fun Z => ∃ G : Set (Set Y), G.Finite ∧ G ⊆ parts B Z ∧ Z ∩ K ⊆ ⋃₀ G) ?_ a
  intro E h ih
  by_cases ne : (E ∩ K).Nonempty
  · by_cases r : Irreducible B (E ∩ K)
    · refine ⟨{closureSet B (E ∩ K)},finite_singleton _,singleton_subset_iff.mpr
        ⟨analytic_closure b,r.closed,closure_le h inter_subset_left⟩,?_⟩
      rw [sUnion_singleton]
      exact subset_closure _ _
    have t := mt (And.intro ne) r
    push Not at t
    obtain ⟨Z,L,u,v,i,z,l⟩ := t
    obtain ⟨G,g,j,q⟩ := ih (E ∩ Z)
      ⟨inter h u,inter_subset_left,fun e => z (e.trans inter_subset_right)⟩
    obtain ⟨P,p,o,d⟩ := ih (E ∩ L)
      ⟨inter h v,inter_subset_left,fun e => l (e.trans inter_subset_right)⟩
    refine ⟨G ∪ P,g.union p,union_subset (j.trans (parts_mono inter_subset_left))
      (o.trans (parts_mono inter_subset_left)),?_⟩
    rw [sUnion_union]
    rintro x ⟨hx,hk⟩
    exact (i ⟨hx,hk⟩).imp (fun a => q ⟨⟨hx,a⟩,hk⟩) (fun a => d ⟨⟨hx,a⟩,hk⟩)
  exact ⟨∅,finite_empty,empty_subset _,fun _ hx => (ne ⟨_,hx⟩).elim⟩
end Oka.Grauert.AnalyticSets
