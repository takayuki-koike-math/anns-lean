module

public import Oka.TopDegreeCompactRank

/-! The top projection formula for compactly supported coefficients over a Stein base of bounded dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open Forster Presentation AnalyticDimension

theorem quotient (t : Upper f M q) (m : Coherent X.R M)
    (n : Coherent Y.R N) {d e : ℕ}
    (u : tuples Y.R (Fin d) ⟶ N) [Epi u]
    (v : tuples Y.R (Fin e) ⟶ kernel u) [Epi v] :
    IsIso (Projection.arrow f N M q) := by
  let C := ShortComplex.mk (v ≫ kernel.ι u) u (by rw [Category.assoc,kernel.condition,comp_zero])
  have he : C.Exact := by
    apply (ShortComplex.exact_iff_epi_kernel_lift C).mpr
    have a : kernel.lift C.g C.f C.zero = v := by
      apply (cancel_mono (kernel.ι C.g)).mp
      rw [kernel.lift_ι]
    rw [a]
    infer_instance
  have : Epi C.g := inferInstanceAs (Epi u)
  exact presented t m C he (tuples_coherent Y.coherent) (tuples_coherent Y.coherent)
    n (summand Y e) (summand Y d)

theorem compact_formula (t : Upper f M q) (m : Coherent X.R M)
    (H : IsStein Y.A) {d : ℕ} (b : Bounded Y.A univ d)
    (n : Coherent Y.R N) (c : IsCompact (moduleSupport N)) :
    IsIso (Projection.arrow f N M q) := by
  obtain ⟨r,u⟩ := generator_bound H n c
  obtain ⟨s,h⟩ := generators_of_dimension H n b u
  let v := Presentation.project s
  have : Epi v := project_epi h
  have y := tuples_coherent (I := Fin (r+d)) Y.coherent
  obtain ⟨l,e⟩ := relation_bound H n c y (tuples_bound Y _) v
  obtain ⟨w,g⟩ := generators_of_dimension H (kernel_coherent v y n) b e
  have := project_epi g
  exact TopDegree.quotient t m n v (Presentation.project w)
end Oka.Grauert.AnalyticSpace.TopDegree
