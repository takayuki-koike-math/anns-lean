module

public import Oka.AnalyticSetsLocallyFinite

/-! Every locally finite union is analytic. An irreducible analytic subset covered by such a family lies in a single member. -/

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

theorem Local.small (l : Local G) (p : Y) :
    ∃ P ⊆ G, P.Finite ∧ ∀ᶠ y in 𝓝 p, y ∈ ⋃₀ P ↔ y ∈ ⋃₀ G := by
  obtain ⟨U,u,k⟩ := l p
  let P := {Z ∈ G | (Z ∩ U).Nonempty}
  have i : P ⊆ G := fun _ h => h.1
  refine ⟨P,i,(k.image Subtype.val).subset (fun Z z => ⟨⟨Z,z.1⟩,z.2,rfl⟩),?_⟩
  filter_upwards [u] with y hy
  refine ⟨fun h => sUnion_mono i h,?_⟩
  rintro ⟨Z,hz,hw⟩
  exact ⟨Z,⟨hz,y,hw,hy⟩,hw⟩

theorem Local.analytic (l : Local G) (h : ∀ Z ∈ G, AnalyticSubset B Z) :
    AnalyticSubset B (⋃₀ G) := by
  rw [analytic_iff_equations]
  intro p
  obtain ⟨P,i,k,e⟩ := l.small p
  exact (analytic_iff_equations.mp (finite_union k fun _ t => h _ (i t)) p).congr e

theorem Local.mono (l : Local G) (i : P ⊆ G) : Local P := by
  intro p
  obtain ⟨U,u,k⟩ := l p
  let f : P → G := fun x => ⟨x.val,i x.property⟩
  have j : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : G => x.val) h)
  exact ⟨U,u,k.preimage j.injOn⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b

theorem Irreducible.member (a : AnalyticSubset B E) (r : Irreducible B E) (l : Local G)
    (h : ∀ Z ∈ G, AnalyticSubset B Z) (k : E ⊆ ⋃₀ G) : ∃ Z ∈ G, E ⊆ Z := by
  obtain ⟨p,hp⟩ := r.1
  obtain ⟨P,i,f,e⟩ := l.small p
  have t : ∀ L ∈ P, AnalyticSubset B L := fun _ u => h _ (i u)
  have m := r.identity b a (finite_union f t) hp (e.mono fun _ u hy => u.mpr (k hy))
  obtain ⟨Z,z,w⟩ := r.finite f t m
  exact ⟨Z,i z,w⟩
end Oka.Grauert.AnalyticSets
