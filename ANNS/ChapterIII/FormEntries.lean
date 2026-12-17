module

public import ANNS.ChapterIII.FormDisplay

/-! # ANNS III.2.17. The simultaneous change of holomorphic coordinates and of local frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

namespace Display

variable {P} (a b c : P.Display)

abbrev coords : H a.dim → H b.dim := b.e ∘ a.e.symm

theorem substitution (h : a.base ≤ b.base) : Substitution (a.coords b) a.domain b.domain :=
  ⟨fun _ hy ↦ a.analytic hy (good_chart b.admitted (b.source (h (a.from_domain hy)))),
    fun _ hy ↦ b.to_domain (h (a.from_domain hy))⟩

def coefficient (i j : Fin r) (x : X) :=
  a.frame.read x (b.frame.write x (Pi.single j 1)) i

theorem coefficient_good (i j : Fin r) (ha : x ∈ a.base) (hb : x ∈ b.base) :
    A.Good (a.coefficient b i j) x :=
  good_pi.mp ((a.frame.good_iff (a.valid ha)).mp (b.frame.column_good (b.valid hb) j)) i

theorem coefficient_formula (hb : x ∈ b.base)
    (v : V x) (i : Fin r) :
    a.frame.read x v i = ∑ j, a.coefficient b i j x * b.frame.read x v j := by
  have hs : ∑ j, (b.frame.read x v j) • (Pi.single j 1 : H r) = b.frame.read x v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg (fun w ↦ a.frame.read x (b.frame.write x w)) hs
  simp only [map_sum,map_smul,b.frame.write_read (b.valid hb)] at he
  rw [← he,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem analytic_coeff (h : a.base ≤ b.base) (i j : Fin r) :
    AnalyticOnNhd ℂ (a.coefficient b i j ∘ a.e.symm) a.domain :=
  fun _ hy ↦ a.analytic hy (a.coefficient_good b i j (a.from_domain hy) (h (a.from_domain hy)))

def entries (h : a.base ≤ b.base) : Entries a.domain r r := fun i j ↦
  ofSmooth (a.coefficient b i j ∘ a.e.symm) (fun y hy ↦
    (((a.analytic_coeff b h i j y hy).contDiffAt).restrict_scalars ℝ).contDiffWithinAt)

theorem entries_eq (h : a.base ≤ b.base) (i j : Fin r)
    {y : H a.dim} (hy : y ∈ a.domain) :
    (a.entries b h i j).val =ᶠ[𝓝 y] (a.coefficient b i j ∘ a.e.symm) := ofSmooth_eq _ _ hy

theorem hol_entries (h : a.base ≤ b.base) : HolomorphicEntries (a.entries b h) :=
  fun i j y hy ↦ (a.analytic_coeff b h i j y hy).congr (a.entries_eq b h i j hy).symm

def transform (h : a.base ≤ b.base) :
    Column b.domain r →ₗ[ℂ] Column a.domain r :=
  act (a.substitution b h) (a.entries b h)

theorem transform_anti (h : a.base ≤ b.base) (v : Column b.domain r) :
    component a.domain r .anti (a.transform b h v) =
      a.transform b h (component b.domain r .anti v) :=
  formula_145_frame (a.substitution b h) (a.hol_entries b h) v

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
