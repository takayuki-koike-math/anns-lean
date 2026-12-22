module

public import ANNS.ChapterIII.AtFibreCoordinates
public import ANNS.ChapterIII.FibreEndomorphism
public import ANNS.ChapterIII.CurvatureCost

/-! # ANNS III.2.107–108. The curvature endomorphism descends to each fibre -/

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

def testA (p q : ℕ) : Module.End ℂ (Tests P p q) :=
  ((nakano g h ⊤).comp (tests P p q).subtype).codRestrict _ fun u ↦ by
    obtain ⟨K,hk,hu⟩ := test_compact u
    refine ⟨nakano_type g h (test_degree u),K,hk,?_⟩
    intro a z hz
    change values (nakano g h ⊤ u.val) a z = 0
    rw [nakano_values,hu a z hz,map_zero]

theorem testA_val (v : Tests P p q) :
    (testA g h p q v).val = nakano g h ⊤ v.val := rfl

theorem testA_ker (p q : ℕ) (x : X) :
    (atFibre g h p q x).ker ≤ ((atFibre g h p q x).comp (testA g h p q)).ker := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have e (w : Tests P p q) : atFibre g h p q x w = 0 ↔ values w.val a z = 0 := by
    have ht := atFibre_vanish g h w a z
    rwa [show a.val.e.symm z = x from a.val.e.left_inv (a.val.source ha)] at ht
  rw [LinearMap.comp_apply,e,testA_val,nakano_values,(e v).mp hv,map_zero]

theorem exists_atA (p q : ℕ) (x : X) :
    ∃ T : Module.End ℂ (Fibre g h p q x), ∀ v,
      T (atFibre g h p q x v) = atFibre g h p q x (testA g h p q v) :=
  L2Existence.exists_descend (E := Tests P p q) (F := Fibre g h p q x)
    (atFibre g h p q x) (testA g h p q) (atFibre_onto g h p q x) (testA_ker g h p q x)

/-- The curvature endomorphism on the finite-dimensional fibre, with
the same formula as on compact smooth forms. -/
def atA (p q : ℕ) (x : X) : Module.End ℂ (Fibre g h p q x) :=
  (exists_atA g h p q x).choose

theorem atA_apply (v : Tests P p q) (x : X) :
    atA g h p q x (atFibre g h p q x v) = atFibre g h p q x (testA g h p q v) :=
  by
    unfold atA
    exact (exists_atA g h p q x).choose_spec v

theorem charge_eq (v : Tests P p q) (x : X) :
    charge g h v x =
      (⟪atFibre g h p q x v,atA g h p q x (atFibre g h p q x v)⟫_ℂ).re := by
  rw [atA_apply,atFibre_inner,testA_val]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
