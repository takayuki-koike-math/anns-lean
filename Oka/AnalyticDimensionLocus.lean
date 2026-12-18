module

public import Oka.AnalyticDimensionModel
public import Oka.AnalyticDimensionStrata
public import Oka.LocalAnalyticSets

/-! Dimension loci on arbitrary analytic subsets of abstract analytic spaces are analytic, with the full local ring definition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {Z : Set V} {u : X → V} {v : V → X}

open scoped ENat

theorem vanishing_ne_top (A : Functions X) (h : p ∈ E) : vanishing A E p ≠ ⊤ := by
  intro t
  have k : (1 : baseStalk A p) ∈ vanishing A E p := by rw [t]; trivial
  exact one_ne_zero (((vanishes_iff rep_one).mp k).self_of_nhds h)

theorem localDim_finite (a : Atlas A) (h : p ∈ E) :
    ∃ n : ℕ, localDim A E p = n := by
  let _ : IsNoetherianRing (baseStalk A p) := StalkRing.noetherian A.trivialThickening a p
  let _ : IsLocalRing (baseStalk A p) := StalkRing.isLocal A.trivialThickening a p
  let _ : Nontrivial (germRing A E p) := Ideal.Quotient.nontrivial_iff.mpr (vanishing_ne_top A h)
  let _ : IsLocalRing (germRing A E p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (vanishing A E p)) Ideal.Quotient.mk_surjective
  exact finite_value (germRing A E p)

theorem pull_equations (m : Normalize.Model A Z u v p) {D : Set V}
    (t : Second.AnalyticSetAt D (u p)) : EquationsAt A (u ⁻¹' D) p := by
  obtain ⟨n,g,hg,l⟩ := t
  have b (i : Fin n) : Normalize.Hol A p (g i ∘ u) :=
    (m.atPoint.represent _).mpr ⟨_,hg i,EventuallyEq.rfl⟩
  obtain ⟨W,w,o,hp⟩ := mem_nhds_iff.mp
    ((m.atPoint.cont.eventually l).and (eventually_all.mpr fun i => (b i).near))
  let U : Opens X := ⟨W,o⟩
  choose s hs using fun i => Normalize.glue (U := U) (fun _ t => (w t).2 i)
  refine ⟨U,hp,Fin n,inferInstance,s,fun x => ?_⟩
  simp only [hs]
  exact (w x.property).1

def locus (A : Functions X) (E : Set X) (d : WithBot ℕ∞) :=
  {x | x ∈ E ∧ d ≤ localDim A E x}

theorem locus_analytic (a : Atlas A) (h : AnalyticSubset A E) {d : WithBot ℕ∞} (hd : ⊥ < d) :
    AnalyticSubset A (locus A E d) := by
  apply analytic_iff_equations.mpr
  intro p
  obtain ⟨n,Z,u,v,m⟩ := exists_model a p
  have k := part_analytic m h
  apply (pull_equations m (strata k hd).1).congr
  filter_upwards [m.near,m.atPoint.cont.eventually (Third.analytic_near k)] with x t l
  change d ≤ dim (part Z v E) (u x) ↔ x ∈ E ∧ d ≤ localDim A E x
  rw [dimension_model t]
  refine ⟨fun b => ⟨?_,b⟩,And.right⟩
  by_contra e
  have z : u x ∉ part Z v E := fun w => e (t.atPoint.left ▸
    (show v (u x) ∈ E from w.2))
  exact ((off l z).trans_lt hd).not_ge b
end Oka.Grauert.AnalyticDimension
