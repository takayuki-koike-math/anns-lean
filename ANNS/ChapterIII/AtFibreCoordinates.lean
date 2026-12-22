module

public import ANNS.ChapterIII.FiniteFibreQuotient

/-! # ANNS III.2.107–108. The pointwise quotient has exactly the expected nullspace -/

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

def readAt (p q : ℕ) (a : P.Inside ⊤) (z : a.val.domain) :
    Tests P p q →ₗ[ℂ] Coeff a.val.dim r where
  toFun v := values v.val a z
  map_add' v w := values_add v.val w.val a z
  map_smul' c v := values_smul v.val c a z

theorem atFibre_vanish (v : Tests P p q) (a : P.Inside ⊤) (z : a.val.domain) :
    atFibre g h p q (a.val.e.symm z) v = 0 ↔ values v.val a z = 0 := by
  rw [← norm_eq_zero,← sq_eq_zero_iff,atFibre_norm_sq,point_at]
  constructor
  · intro he
    by_contra hn
    exact (Complex.pos_iff.mp (point_pos g h v.val a z hn)).1.ne' he
  intro he
  rw [pointPair,he,fiber_zero,Complex.zero_re]

theorem atFibre_ker (p q : ℕ) (a : P.Inside ⊤) (z : a.val.domain) :
    (atFibre g h p q (a.val.e.symm z)).ker = (readAt p q a z).ker := by
  ext v
  exact atFibre_vanish g h v a z

theorem atFibre_range_finite (p q : ℕ) (x : X) :
    FiniteDimensional ℂ (atFibre g h p q x).range := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have H : FiniteDimensional ℂ (Alg a.val.dim) := Module.Finite.of_basis (exteriorBasis _)
  have he := atFibre_ker g h p q a z
  rw [show a.val.e.symm z = x from a.val.e.left_inv (a.val.source ha)] at he
  exact L2Existence.finite_range (E := Tests P p q) (F := Fibre g h p q x) (G := Coeff a.val.dim r)
    (j := atFibre g h p q x) (t := readAt p q a z) he

theorem atFibre_onto (p q : ℕ) (x : X) : Function.Surjective (atFibre g h p q x) :=
  L2Existence.surjective_of_closed (E := Tests P p q) (F := Fibre g h p q x)
    (j := atFibre g h p q x) (atFibre_dense g h p q x) (atFibre_range_finite g h p q x)

instance : FiniteDimensional ℂ (Fibre g h p q x) :=
  L2Existence.finite_of_finite_range (E := Tests P p q) (F := Fibre g h p q x)
    (j := atFibre g h p q x) (atFibre_dense g h p q x) (atFibre_range_finite g h p q x)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
