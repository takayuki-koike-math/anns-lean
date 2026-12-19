module

public import ANNS.ChapterIII.SmoothDolbeaultTests

/-! # ANNS III.2.107. Faithfulness of the integrated metric on compactly supported smooth forms -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


theorem l2_definite {u : P.MixedForm ⊤} (hu : Compact u) (he : l2 g h u u = 0) :
    u = 0 := by
  have hi : Integrable (point g h u u) (dV g) := point_integrable g h (Or.inl hu)
  have hz : (∫ x,(point g h u u x).re ∂dV g) = 0 :=
    (show (∫ x,(point g h u u x).re ∂dV g) = (l2 g h u u).re from integral_re hi).trans
      (congrArg Complex.re he)
  have ht (x) := (Complex.nonneg_iff.mp (point_ge g h u x)).1
  have h0 : (fun x ↦ (point g h u u x).re) =ᵐ[dV g] 0 :=
    (integral_eq_zero_iff_of_nonneg ht hi.re).mp hz
  have hw := Measure.eq_of_ae_eq h0 (Complex.continuous_re.comp (point_continuous g h u u))
    continuous_const
  apply local_zero g h
  intro x hx
  obtain ⟨a,ha⟩ := inside P hx
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  refine ⟨a,z,a.val.e.left_inv (a.val.source ha),?_⟩
  by_contra hn
  have hp : 0 < point g h u u x := by
    rw [point_chart g h _ _ a ha]
    exact point_pos g h u a z hn
  exact (Complex.pos_iff.mp hp).1.ne' (congrFun hw x)

theorem l2_add_right {u : P.MixedForm ⊤} (hu : Compact u) (v w : P.MixedForm ⊤) :
    l2 g h u (v+w) = l2 g h u v + l2 g h u w := by
  rw [l2_symm,l2_add g h v w hu,map_add,← l2_symm,← l2_symm]

omit [T2Space X] in
theorem l2_smul_right (u v : P.MixedForm ⊤) (c : ℂ) :
    l2 g h u (c • v) = conj c * l2 g h u v := by
  simp only [l2,point_smul',integral_const_mul]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
