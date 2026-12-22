module

public import ANNS.ChapterIII.SerrePartnerDisplay
public import ANNS.ChapterIII.FormScalarAction
public import ANNS.ChapterIII.LocalAnticommute

/-! # ANNS III.2.121. Contraction after exterior multiplication, independent of displays -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open WithFrame.Connection
variable {k l : ℕ} (w : Q.Form U k l) (v : P.Form U p q)

theorem contract_change (a b : P.Display) (ha : x ∈ a.base) (hb : x ∈ b.base)
    (u v : Fin r → Bidegree.Alg a.dim) :
    ∑ k, (∑ i, (B.display a).coefficient (B.display b) k i x • u i) *
      (∑ j, a.coefficient b k j x • v j) = ∑ i, u i * v i := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,mul_comm (a.coefficient b _ _ x),B.cancel_change a b ha hb,ite_smul,zero_smul,one_smul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def localWedge (a : P.Inside U) : Local a.val.domain :=
  ∑ i, (show Local a.val.domain from w.val (B.inside a) i) * v.val a i

theorem localWedge_point (a : P.Inside U) (hx : x ∈ a.val.base) :
    Bidegree.evaluate a.val.domain (a.val.e x) (B.localWedge w v a) =
      ∑ i, (show Bidegree.Alg a.val.dim from Form.point w (B.display a.val) x i) *
        Form.point v a.val x i := by
  rw [localWedge,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wedge_eval,Form.point_eq w _ (B.inside a).property hx,Form.point_eq v _ a.property hx]
  rfl

theorem contract_transform (a b : P.Inside U) (ha : x ∈ a.val.base) (hb : x ∈ b.val.base) :
    Bidegree.evaluate a.val.domain (a.val.e x) (B.localWedge w v a) =
      Bidegree.back (Jacobian.hol (a.val.coords b.val) (a.val.e x))
        (Bidegree.evaluate b.val.domain (b.val.e x) (B.localWedge w v b)) := by
  rw [B.localWedge_point w v a ha,B.localWedge_point w v b hb,map_sum]
  simp only [map_mul,Form.point_change w (B.display a.val) (B.display b.val) ha hb
    (a.property ha),Form.point_change v a.val b.val ha hb (a.property ha)]
  exact B.contract_change a.val b.val ha hb
    (fun i ↦ Bidegree.back (Jacobian.hol (a.val.coords b.val) (a.val.e x))
      (Form.point w (B.display b.val) x i))
    (fun i ↦ Bidegree.back (Jacobian.hol (a.val.coords b.val) (a.val.e x))
      (Form.point v b.val x i))

def wedge : P.BaseForm U where
  val := B.localWedge w v
  change a b ha hb h := by
    apply Bidegree.evaluate_ext
    intro z hz
    have e := B.contract_transform w v ⟨a,ha⟩ ⟨b,hb⟩ (a.from_domain hz) (h (a.from_domain hz))
    change Bidegree.evaluate _ _ _ =
      Bidegree.evaluate _ _ ((a.substitution b h).pullForm _)
    rw [(a.substitution b h).pullForm_apply _ hz]
    simp only [a.e.right_inv hz.1] at e
    exact e

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
