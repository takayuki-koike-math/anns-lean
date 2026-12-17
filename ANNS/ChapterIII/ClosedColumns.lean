module

public import ANNS.ChapterIII.DolbeaultSheaf
public import ANNS.ChapterIII.ZeroDbarForms

/-! # ANNS III.2.17. The scalar Hartogs criterion in every coordinate column of a section. -/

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

namespace Form

variable {P} (v w : P.Form U p q) (a b : P.Display)

open Positivity

theorem dbar_coord (i : Fin r) (ha : a.base ≤ U) :
    (P.dbar U p q v).val ⟨a,ha⟩ i =
      ∑ J : Index p a.dim, ∑ K : Index q a.dim, ∑ j : Fin a.dim,
        partialOp (direction a.domain) .anti j (readCoeff J K (v.val ⟨a,ha⟩ i)) ⊗ₜ[ℂ]
          (basisGen .anti j * monomial J K) :=
  coordinate_formula (degree v a ha i)

variable (s : P.Form U p 0)

theorem zero_iff :
    P.dbar U p 0 s = 0 ↔
      ∀ (a : P.Display) (ha : a.base ≤ U) (i : Fin r) (J : Index p a.dim),
        AnalyticOnNhd ℂ (readCoeff J (emptyIndex a.dim) (s.val ⟨a,ha⟩ i)).val a.domain := by
  constructor
  · intro h a ha i
    apply (zero_iff_coeff (degree s a ha i)).mp
    rw [← P.formula_145,h]
    rfl
  · exact fun h ↦ ext fun a ha i ↦ (zero_iff_coeff (degree s a ha i)).mpr (h a ha i)

theorem good_point (h : P.dbar U p 0 s = 0) (hx : x ∈ a.base) (hu : x ∈ U)
    (i : Fin r) (d : Bidegree.Alg a.dim →ₗ[ℂ] ℂ) :
    A.Good (fun y ↦ d (point s a y i)) x := by
  let b := a.cut U
  have hy : a.e x ∈ b.domain := b.to_domain ⟨hx,hu⟩
  have hz : onForms b.domain .anti (s.val ⟨b,a.cut_in U⟩ i) = 0 := by
    rw [← P.formula_145,h]
    rfl
  have he := (zero_iff_analytic (degree s b (a.cut_in U) i)).mp hz d _ hy
  apply (Atlas.good_iff a.admitted (a.source hx)).mpr
  exact he.congr ((b.domain.isOpen.eventually_mem hy).mono fun _ hk ↦
    congrArg d (point_column s a i hk).symm)

end Form

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
