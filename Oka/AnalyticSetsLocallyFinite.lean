module

public import Oka.AnalyticSetsMaximal

/-! Local finiteness of maximal irreducible analytic subsets, finiteness on compact sets, and global countability. -/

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

abbrev Local (G : Set (Set Y)) := LocallyFinite (fun Z : G => Z.val)

variable (a : AnalyticSubset B E)
include b a

theorem locally_finite : Local (components B E) := by
  intro p
  obtain ⟨U,G,u,g,i,e⟩ := local_trace b a p
  refine ⟨U,U.isOpen.mem_nhds u,
    (g.preimage (f := fun Z : components B E => Z.val) Subtype.val_injective.injOn).subset ?_⟩
  intro Z hz
  obtain ⟨L,l,k⟩ := e Z.val Z.property.1 hz
  have t : Z.val = L := Set.Subset.antisymm k (Z.property.2
    (i l) k)
  exact show Z.val ∈ G from t.symm ▸ l

theorem on_compact (k : IsCompact K) :
    {Z ∈ components B E | (Z ∩ K).Nonempty}.Finite := by
  have h := (locally_finite b a).finite_nonempty_inter_compact k
  exact (h.image Subtype.val).subset fun Z z => ⟨⟨Z,z.1⟩,z.2,rfl⟩

theorem countable : (components B E).Countable := by
  have h (n : ℕ) := on_compact b a (isCompact_compactCovering Y n)
  apply (countable_iUnion fun n => (h n).countable).mono
  intro Z hz
  obtain ⟨p,hp⟩ := hz.1.2.1.1
  have t : p ∈ ⋃ n, compactCovering Y n := by rw [iUnion_compactCovering]; trivial
  obtain ⟨n,hn⟩ := mem_iUnion.mp t
  exact mem_iUnion.mpr ⟨n,hz,p,hp,hn⟩

theorem compact_components (k : IsCompact E) : (components B E).Finite := by
  apply (on_compact b a k).subset
  intro Z h
  obtain ⟨p,hp⟩ := h.1.2.1.1
  exact ⟨h,p,hp,h.1.2.2 hp⟩
end Oka.Grauert.AnalyticSets
