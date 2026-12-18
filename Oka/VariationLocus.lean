module

public import Oka.VariationComponent

/-! Over a smooth curve the nonflat locus of a torsion-free coherent sheaf consists of the support on collapsed components and is analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule Flatness AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))
variable [T2Space X] [T2Space Y] [SecondCountableTopology D]

omit [T2Space X] in
theorem analytic_clopen {Z : Set X} (A : Functions X) (h : IsClopen Z) :
    AnalyticSubset A Z := by
  apply analytic_iff_equations.mpr
  intro x
  by_cases hx : x ∈ Z
  · apply (analytic_iff_equations.mp (analytic_univ A) x).congr
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    exact iff_of_true (mem_univ _) hy
  · apply (EquationsAt.empty A x).congr
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds (show x ∈ Zᶜ from hx)] with y hy
    exact iff_of_false (notMem_empty _) hy

variable (hM : Coherent _ M) (hn : n = 1) (t : ∀ x, TorsionFreeAtSource M x)
include hM hn t

omit [T2Space X] [T2Space Y] [SecondCountableTopology D] in
theorem nonflat_eq :
    {x | ¬ FlatAt g M x} = moduleSupport M ∩ {x | NonconstantAt f x}ᶜ := by
  ext x
  simp only [mem_ofPred_eq,mem_inter_iff,mem_compl_iff,flat_iff g M x hM.1 hn (t x),not_imp]

theorem nonflat_analytic :
    AnalyticSubset (manifold (Fin d → ℂ) D) {x | ¬ FlatAt g M x} := by
  rw [nonflat_eq g M hM hn t]
  exact analytic_inter (support_analytic (manifold_atlas D) hM)
    (analytic_clopen _ (clopen_nonconstant g).compl)

theorem flat_open : IsOpen {x | FlatAt g M x} :=
  isClosed_compl_iff.mp (nonflat_analytic g M hM hn t).closed

theorem flat_of_nonconstant [PreconnectedSpace D] (v : ∃ y z, f y ≠ f z) (x : D) :
    FlatAt g M x :=
  Variation.over_curve g M x hM.1 hn (t x) (everywhere g v x)
end Oka.Grauert.Variation
