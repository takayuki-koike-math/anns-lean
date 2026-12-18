module

public import Oka.NullRelations

/-! Analyticity of every jump locus for the nilpotence index, including the support as its first threshold. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (hS : Coherent S (SheafOfModules.unit S))

variable (f : J → Coeff S ⊤)

include D b hS

theorem containment (K : Ideal (Coeff S U)) (hk : K.FG) (hp : p ∈ U) :
    EquationsAt B {y | ∃ hy : y ∈ U, ¬ Ideal.map (germ S hy) K ≤ idealAt f y} p := by
  obtain ⟨s,hs⟩ := hk
  change Ideal.span (s : Set (Coeff S U)) = K at hs
  let t (j : J) := ρ S (le_top : U ≤ ⊤) (f j)
  have eq : (⋃ a : s, missing t a.val) =
      {y | ∃ hy : y ∈ U, ¬ Ideal.map (germ S hy) K ≤ idealAt f y} := by
    ext y
    simp only [mem_iUnion,missing,Set.mem_ofPred_eq,← hs,
      Ideal.map_le_iff_le_comap,Ideal.span_le]
    constructor
    · rintro ⟨a,hy,h⟩
      refine ⟨hy,fun k => h ?_⟩
      rw [show generated t hy = _ from restricted f le_top hy]
      exact k a.property
    rintro ⟨hy,h⟩
    obtain ⟨a,ha,he⟩ := Set.not_subset.mp h
    refine ⟨⟨a,ha⟩,hy,?_⟩
    rw [show generated t hy = _ from restricted f le_top hy]
    exact he
  rw [← eq]
  exact EquationsAt.finite_union fun a => equations D b hS t a.val hp

theorem jump (n : ℕ) : AnalyticSubset B {y | n < index D b f y} := by
  rw [analytic_iff_equations]
  intro p
  obtain ⟨U,hp,I,fi,s,hs⟩ := generating (finite D b (analytic D f)) p
  let _ := sectionRing D U
  let t (j : I) : Coeff S U := (s j).val
  have ht : (Ideal.span (range t)).FG := Submodule.fg_span (finite_range t)
  apply (containment D b hS f (Ideal.span (range t) ^ n) (Ideal.FG.pow ht) hp).congr
  filter_upwards [U.isOpen.mem_nhds hp] with y hy
  rw [← not_le,index_le]
  have e : Ideal.map (germ S hy) (Ideal.span (range t) ^ n) = radicalAt D f y ^ n := by
    rw [map_generated D t hy n,show generated t hy = _ from generators D b f s hs hy]
  exact ⟨fun ⟨_,h⟩ => fun k => h (e.le.trans k),fun h => ⟨hy,fun k => h (e.ge.trans k)⟩⟩
end Oka.Grauert.Nullstellensatz
