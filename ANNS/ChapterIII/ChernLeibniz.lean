module

public import ANNS.ChapterIII.WirtingerSymbol

/-! # ANNS III.2.107. First-order rules in an arbitrary bundle display, with the connection term retained -/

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

variable {f : X → ℂ} (hf : P.SmoothOn ⊤ f)

theorem principal_read (a : P.Inside ⊤) (z : a.val.domain) (t : Side)
    (u : P.MixedForm ⊤) (i : Fin r) :
    principal t (f ∘ a.val.e.symm) z (values u a z) i =
      Bidegree.evaluate a.val.domain z (onForms a.val.domain t
        (WithFrame.Connection.scalar a.val.domain (hf.read a))) * values u a z i := by
  rw [← principal_apply (hf.read a) t z.property]
  have he : (hf.read a).val =ᶠ[𝓝 (z : H a.val.dim)] f ∘ a.val.e.symm :=
    (a.val.domain.isOpen.eventually_mem z.property).mono fun _ h ↦ hf.read_eq a h
  rw [principal,principal,he.fderiv_eq]

theorem component_product (a : P.Inside ⊤) (z : a.val.domain) (t : Side)
    (u : P.MixedForm ⊤) (i : Fin r) :
    Bidegree.evaluate a.val.domain z
      (onForms a.val.domain t ((hf.form.wedge u).val a i)) =
      f (a.val.e.symm z) • Bidegree.evaluate a.val.domain z
        (onForms a.val.domain t (u.val a i)) +
        principal t (f ∘ a.val.e.symm) z (values u a z) i := by
  change Bidegree.evaluate _ _ (onForms _ t
    (WithFrame.Connection.scalar a.val.domain (hf.read a) * u.val a i)) = _
  rw [partial_wedge t (scalar_degree (hf.read a)),Nat.add_zero,pow_zero,one_smul,
    map_add,wedge_eval,wedge_eval,scalar_eval,hf.read_eq _ z.property,smul_mul_assoc,one_mul,
    principal_read hf a z t u i,add_comm]
  rfl

theorem rule_anti (u : P.MixedForm ⊤) (a : P.Inside ⊤) (z : a.val.domain) :
    values (anti P ⊤ (hf.form.wedge u)) a z =
      f (a.val.e.symm z) • values (anti P ⊤ u) a z +
        principal .anti (f ∘ a.val.e.symm) z (values u a z) :=
  funext (component_product hf a z .anti u)

theorem rule_hol (u : P.MixedForm ⊤) (a : P.Inside ⊤) (z : a.val.domain) :
    values (hol h ⊤ (hf.form.wedge u)) a z =
      f (a.val.e.symm z) • values (hol h ⊤ u) a z +
        principal .hol (f ∘ a.val.e.symm) z (values u a z) := by
  funext i
  simp only [values,hol_val,holOp_apply,Pi.add_apply,Pi.smul_apply,map_add,component_apply,
    smul_add]
  rw [component_product hf a z .hol u i,add_right_comm]
  congr 1
  congr 1
  change Bidegree.evaluate a.val.domain z (∑ j,h.Γ a.val i j * (hf.form.wedge u).val a j) =
    f (a.val.e.symm z) • Bidegree.evaluate a.val.domain z (∑ j,h.Γ a.val i j * u.val a j)
  rw [map_sum,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [wedge_eval,wedge_eval,show Bidegree.evaluate a.val.domain z ((hf.form.wedge u).val a j) =
      f (a.val.e.symm z) • Bidegree.evaluate a.val.domain z (u.val a j) from
      congrFun (multiple_values hf u a z) j,mul_smul_comm]

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
