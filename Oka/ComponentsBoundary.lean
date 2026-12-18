module

public import Oka.ComponentsFibre

/-! The exceptional set includes component intersections and all loci where the incidence conditions differ from their generic values. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {P Q : Set Y} {I : Type}
variable (G : I → Set Y) (l : LocallyFinite G) (t : ∀ i, AnalyticSubset B (G i))

def others (B : Functions Y) (E P : Set Y) := ⋃₀ (components B E \ {P})

def exceptional (B : Functions Y) (E P : Set Y) :=
  jumps G P ∪ others B E P

def boundary (B : Functions Y) (E : Set Y) :=
  ⋃ P : components B E, P.val ∩ exceptional G B E P.val

theorem boundary_le (B : Functions Y) (E : Set Y) : boundary G B E ⊆ E := by
  intro p hp
  obtain ⟨P,k,_⟩ := mem_iUnion.mp hp
  exact P.property.1.2.2 k

theorem avoid_boundary (h : P ∈ components B E) (hp : p ∈ P)
    (d : p ∉ boundary G B E) : p ∉ exceptional G B E P :=
  fun k => d (mem_iUnion.mpr ⟨⟨P,h⟩,hp,k⟩)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (a : AnalyticSubset B E)
include b a l t

theorem exceptional_analytic (P : Set Y) : AnalyticSubset B (exceptional G B E P) :=
  AnalyticSets.union (jumps_analytic G P l t) (subfamily b a sdiff_subset)

theorem boundary_analytic : AnalyticSubset B (boundary G B E) :=
  analytic_union (fun P : components B E => P.val ∩ exceptional G B E P.val)
    (shrink _ (locally_finite b a) _ fun _ => inter_subset_left)
    fun P => AnalyticSets.inter P.property.1.1 (exceptional_analytic G l t b a P.val)

theorem proper_boundary (h : P ∈ components B E) : ¬ P ⊆ boundary G B E := by
  intro i
  obtain ⟨Z,j⟩ := member (fun Z : components B E => Z.val ∩ exceptional G B E Z.val)
    (shrink _ (locally_finite b a) _ fun _ => inter_subset_left)
    (fun P => AnalyticSets.inter P.property.1.1 (exceptional_analytic G l t b a P.val))
    b h.1.1 h.1.2.1 i
  have e := (incomparable B E).eq h Z.property (j.trans inter_subset_left)
  have u : P ⊆ exceptional G B E P := by
    have v : P ⊆ exceptional G B E Z.val := j.trans inter_subset_right
    rwa [← e] at v
  rcases h.1.2.1.2 _ _ (jumps_analytic G P l t)
    (subfamily b a (show components B E \ {P} ⊆ components B E from sdiff_subset)) u with k|k
  · have w : P \ jumps G P = ∅ := sdiff_eq_empty.mpr k
    have z := dense _ _ l t b h.1.1 h.1.2.1
    rw [w,closure_empty] at z
    exact h.1.2.1.1.ne_empty z.symm
  exact omitted b a h sdiff_subset (fun r => r.2 rfl) k
end Oka.Grauert.Components
