module

public import ANNS.ChapterIII.MixedFormCutoff
public import ANNS.ChapterIII.SmoothGreenFormula

/-! # ANNS III.2.105. Nondegeneracy against compact tests and uniqueness of formal adjoints -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem test_pos {u : P.MixedForm ⊤} (a : P.Inside ⊤)
    (z : a.val.domain) (hz : values u a z ≠ 0) :
    ∃ v : P.MixedForm ⊤,Compact v ∧ 0 < (l2 g h u v).re := by
  let x := a.val.e.symm z
  obtain ⟨f,hf,hc,hn,hx⟩ := choose_weight P b x
  let v := hf.form.wedge u
  have hv := compact_multiple hf hc u
  refine ⟨v,hv,?_⟩
  have he (y : X) : (point g h u v y).re = f y * (point g h u u y).re := by
    rw [show v = hf.form.wedge u from rfl,point_multiple',Complex.conj_ofReal,
      Complex.re_ofReal_mul]
  have hp : 0 < (point g h u v x).re := by
    rw [he,point_at g h _ _ a z]
    exact mul_pos hx (Complex.pos_iff.mp (point_pos g h u a z hz)).1
  have hi : Integrable (point g h u v) (dV g) := point_integrable g h (Or.inr hv)
  have hr : (∫ y,(point g h u v y).re ∂dV g) = (l2 g h u v).re := integral_re hi
  rw [← hr]
  refine integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp (point_continuous g h u v))
    hi.re (fun y ↦ ?_) hp.ne'
  rw [he]
  exact mul_nonneg (hn y) (Complex.nonneg_iff.mp (point_ge g h u y)).1

theorem l2_separates {u v : P.MixedForm ⊤}
    (he : ∀ w : P.MixedForm ⊤,Compact w → l2 g h u w = l2 g h v w) : u = v := by
  apply Subtype.ext
  funext a i
  apply Bidegree.evaluate_ext
  intro z hz
  have he' : values (u-v) a ⟨z,hz⟩ = 0 := by
    by_contra hne
    obtain ⟨w,hw,hpos⟩ := test_pos g h a ⟨z,hz⟩ hne
    rw [l2_sub _ _ _ _ hw,he w hw,sub_self,Complex.zero_re] at hpos
    exact (lt_irrefl _ hpos)
  apply sub_eq_zero.mp
  exact (map_sub (Bidegree.evaluate a.val.domain z) (u.val a i) (v.val a i)).symm.trans
    (congrFun he' i)

theorem Formal.unique {D B C : Module.End ℂ (P.MixedForm ⊤)}
    (hb : Formal g h D B) (hc : Formal g h D C) : B = C :=
  LinearMap.ext fun u ↦ l2_separates g h fun v hv ↦
    (hb u v (Or.inr hv)).trans (hc u v (Or.inr hv)).symm

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
