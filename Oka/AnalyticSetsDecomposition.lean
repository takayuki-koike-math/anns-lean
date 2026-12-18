module

public import Oka.AnalyticSetsFamilies

/-! Uniqueness of the locally finite decomposition into pairwise incomparable irreducible analytic subsets. -/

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

theorem incomparable (B : Functions Y) (E : Set Y) :
    IsAntichain (· ⊆ ·) (components B E) :=
  fun _ h _ k n i => n (Subset.antisymm i (h.2 k.1 i))

def Decomposition (B : Functions Y) (E : Set Y) (G : Set (Set Y)) : Prop :=
  Local G ∧ (∀ Z ∈ G, AnalyticSubset B Z ∧ Irreducible B Z) ∧
    IsAntichain (· ⊆ ·) G ∧ ⋃₀ G = E

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b

theorem unique (d : Decomposition B E G) : G = components B E := by
  obtain ⟨l,t,w,e⟩ := d
  have i : G ⊆ parts B E := fun Z h =>
    ⟨(t Z h).1,(t Z h).2,fun x hx => e ▸ (mem_sUnion.mpr ⟨Z,h,hx⟩ : x ∈ ⋃₀ G)⟩
  have k (Z) (h : Z ∈ parts B E) : ∃ L ∈ G, Z ⊆ L :=
    h.2.1.member b h.1 l (fun _ m => (t _ m).1) (by rw [e]; exact h.2.2)
  apply Set.Subset.antisymm
  · intro Z hz
    refine ⟨i hz,?_⟩
    intro P hp j
    obtain ⟨L,u,v⟩ := k P hp
    exact v.trans (w.eq hz u (le_trans j v)).ge
  intro Z hz
  obtain ⟨L,u,v⟩ := k Z hz.1
  exact (Set.Subset.antisymm v (hz.2 (i u) v)).symm ▸ u

theorem decomposition (a : AnalyticSubset B E) : ∃! G, Decomposition B E G := by
  refine ⟨components B E,⟨locally_finite b a,?_,incomparable B E,cover b a⟩,fun _ d => unique b d⟩
  exact fun _ h => ⟨h.1.1,h.1.2.1⟩
end Oka.Grauert.AnalyticSets
