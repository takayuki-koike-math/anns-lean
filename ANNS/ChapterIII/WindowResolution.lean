module

public import ANNS.ChapterIII.WindowFrame
public import ANNS.ChapterIII.SumProbeIntegral

/-! # ANNS III.2.107. Resolution of the cutoff multiplier on the completed Hermitian L² space -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace Window
variable (W : Window a)


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem recover (x : X) : (W.small.val x : ℂ) * W.big.val x = W.small.val x := by
  by_cases hx : x ∈ tsupport W.small.val
  · rw [(W.plateau x hx).eq_of_nhds,Complex.ofReal_one,mul_one]
  rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_mul]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem resolution_at (u v : Tests P p q) (z : a.val.domain) :
    (factor g a.val.e z : ℂ) *
      point g h v.val (scalarTest W.small.smooth p q u).val (a.val.e.symm z) =
    ∑ i : Slot a.val.dim r p q, coordRead W.big i v z *
      conj (densityRead g h a (W.small.test i) u z) := by
  rw [scalarTest_val,point_symm,point_multiple,map_mul,Complex.conj_ofReal,← point_symm,
    entry_point g h v.val u.val a z,← expand_test a z v,entry_vector,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let x := a.val.e.symm z
  change _ = (W.big.val x : ℂ) * coord i (values v.val a z) *
    conj ((factor g a.val.e z : ℂ) * point g h u.val (W.small.test i).val (a.val.e.symm z))
  rw [map_mul,Complex.conj_ofReal,← point_symm,entry_point g h _ _ a z,
    W.small.test_values,map_smul,LinearMap.smul_apply,smul_eq_mul]
  linear_combination -(factor g a.val.e z : ℂ) * coord i (values v.val a z) *
    entry g h a z (unit i) (values u.val a z) * W.recover x

theorem frame_resolves (p q : ℕ) :
    (W.frame g h p q).resolves (scalarMap g h W.small.toMultiplier p q) := by
  apply resolves_of_dense (embed_dense g h p q)
  intro u v
  rw [scalarMap_apply,embed_inner,l2]
  refine sum_exchange g a _ (point_continuous _ _ _ _) (fun x hx ↦ ?_) _ _ _ _
    (fun i ↦ W.frame_read g h i u) (fun i ↦ W.frame_dual g h i v) (fun z hz ↦ ?_)
  · have hn : x ∉ tsupport W.small.val := fun h ↦ hx (W.small.within_base h)
    rw [scalarTest_val,point_symm,point_multiple]
    simp only [Cut.toMultiplier,image_eq_zero_of_notMem_tsupport hn,Complex.ofReal_zero,
      zero_mul,map_zero]
  exact (W.resolution_at g h u v ⟨_,hz⟩).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [clip_in _ hz])

end Window

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
