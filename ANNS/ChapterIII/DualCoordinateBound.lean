module

public import ANNS.ChapterIII.EnergyOnTuples

/-! # ANNS III.2.107. Uniform comparison of each coordinate with the local Hermitian energy -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

def coordinatesAt (a : P.Inside ⊤) (z : H a.val.dim) :
    Tests P p q →ₗ[ℂ] Coeff a.val.dim r where
  toFun u j := Bidegree.evaluate a.val.domain z (u.val.val a j)
  map_add' u v := funext fun j ↦ map_add _ (u.val.val a j) (v.val.val a j)
  map_smul' c u := funext fun j ↦ map_smul _ c (u.val.val a j)

theorem coordinates_values (u : Tests P p q) (z : a.val.domain) :
    coordinatesAt a z u = values u.val a z := rfl

theorem coordinates_bound (p q : ℕ) (hk : IsCompact K) (ha : K ⊆ a.val.base) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Tests P p q, ∀ z ∈ a.val.domain, a.val.e.symm z ∈ K →
      ∀ i : Slot a.val.dim r p q, ‖coord i (coordinatesAt a z u)‖ ^ 2 ≤ C * energy g h a u z := by
  obtain ⟨C,hC,hv⟩ := compact_metric (image_compact hk ha) (formEnergy g h a (p := p) (q := q))
    ((formEnergy_cont g h a p q).mono (prod_mono (image_sub ha) Subset.rfl))
    (fun z hz ↦ formEnergy_pos g h z (image_sub ha hz)) (fun z _ ↦ formEnergy_smul g h z)
  refine ⟨C,hC,fun u z hz ht i ↦ ?_⟩
  let w : a.val.domain := ⟨z,hz⟩
  have he := hv z ⟨_,ht,a.val.e.right_inv hz.1⟩
    (fun j : Slot a.val.dim r p q ↦ coord j (values u.val a w))
  rw [formEnergy,expand_test] at he
  change _ ≤ C * (factor g a.val.e w * (point g h u.val u.val (a.val.e.symm w)).re)
  rw [entry_point]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2).trans he

def coordRead (c : Cut a) (i : Slot a.val.dim r p q) :
    Tests P p q →ₗ[ℂ] H a.val.dim → ℂ where
  toFun u z := (c.val (a.val.e.symm z) : ℂ) * coord i (coordinatesAt a z u)
  map_add' u v := by
    funext z
    rw [Pi.add_apply,map_add,map_add,mul_add]
  map_smul' d u := by
    funext z
    rw [Pi.smul_apply,map_smul,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem coordRead_fn (c : Cut a) (i : Slot a.val.dim r p q) (u : Tests P p q) :
    ChartFunction a (tsupport c.val) (coordRead c i u) where
  smooth := (c.smooth a).mul
    (smooth_coordinate (u.val.val a i.1) ((exteriorBasis _).coord (code i.2.1 i.2.2)))
  vanish z _ hz := by
    change (c.val (a.val.e.symm z) : ℂ) * _ = _
    rw [image_eq_zero_of_notMem_tsupport hz,Complex.ofReal_zero,zero_mul]

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
