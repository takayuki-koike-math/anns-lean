module

public import ANNS.ChapterIII.DistributionSupport

/-! # ANNS III.2.146. The two compact-support quotients and the canonical comparison -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

variable (P : Presentation A V r)


def sBoundary (k : ℕ) : smooth P k →+ smoothClosed P (k+1) :=
  ((P.closedD ⊤ k).toAddMonoidHom.comp (smooth P k).subtype).codRestrict _
    (fun v => smooth_d P v.property)

def dBoundary (k : ℕ) : dist P k →+ distClosed P (k+1) :=
  ((boundary P k).toAddMonoidHom.comp (dist P k).subtype).codRestrict _
    (fun v => dist_d P v.property)

/-- Real compactly supported de Rham cohomology in degree k+1. -/
abbrev SmoothH (k : ℕ) := ↥(smoothClosed P (k+1)) ⧸ (sBoundary P k).range

/-- Compactly supported distribution cohomology in degree k+1. -/
abbrev DistH (k : ℕ) := ↥(distClosed P (k+1)) ⧸ (dBoundary P k).range

def smoothClass (k : ℕ) : smoothClosed P (k+1) →+ SmoothH P k :=
  QuotientAddGroup.mk' _

def distClass (k : ℕ) : distClosed P (k+1) →+ DistH P k :=
  QuotientAddGroup.mk' _

theorem s_equal (v w : smoothClosed P (k+1)) :
    smoothClass P k v = smoothClass P k w ↔
      ∃ u : smooth P k, P.closedD ⊤ k u.val = v.val - w.val := by
  rw [eq_comm]
  refine (QuotientAddGroup.eq (s := (sBoundary P k).range) (a := w) (b := v)).trans ?_
  rw [add_comm (-w) v,← sub_eq_add_neg v w,AddMonoidHom.mem_range]
  exact exists_congr fun _ => Subtype.ext_iff

theorem d_equal (v w : distClosed P (k+1)) :
    distClass P k v = distClass P k w ↔
      ∃ u : dist P k, boundary P k u.val = v.val - w.val := by
  rw [eq_comm]
  refine (QuotientAddGroup.eq (s := (dBoundary P k).range) (a := w) (b := v)).trans ?_
  rw [add_comm (-w) v,← sub_eq_add_neg v w,AddMonoidHom.mem_range]
  exact exists_congr fun _ => Subtype.ext_iff

theorem include_compact {v : P.RealForms ⊤ k} (hv : v ∈ smooth P k) :
    includeSmooth P k v ∈ dist P k := by
  obtain ⟨K,hk,hs⟩ := hv
  exact ⟨K,hk,fun a ha => (congrArg (asCurrent a.domain) (hs a ha)).trans (map_zero _)⟩

def incl (k : ℕ) : smoothClosed P k →+ distClosed P k :=
  ((includeClosed P k).comp (smoothClosed P k).subtype).codRestrict _
    (fun v => include_compact P (v := v.val.val) v.property)

def toCurrents (k : ℕ) : SmoothH P k →+ DistH P k :=
  QuotientAddGroup.map _ _ (incl P (k+1)) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨_,include_compact P u.property⟩,Subtype.ext (include_boundary P u.val)⟩)

theorem toCurrents_class (v : smoothClosed P (k+1)) :
    toCurrents P k (smoothClass P k v) = distClass P k (incl P (k+1) v) := rfl

def forget (k : ℕ) : SmoothH P k →+ P.DR ⊤ (k+1) :=
  QuotientAddGroup.lift _ ((P.drClass ⊤ (k+1)).toAddMonoidHom.comp
    (smoothClosed P (k+1)).subtype) (by
      rintro _ ⟨u,rfl⟩
      change P.drClass ⊤ (k+1) (P.closedD ⊤ k u.val) = 0
      rw [← map_zero (P.drClass ⊤ (k+1)), P.dr_equal_iff, sub_zero]
      exact ⟨u.val,rfl⟩)

theorem forget_class (v : smoothClosed P (k+1)) :
    forget P k (smoothClass P k v) = P.drClass ⊤ (k+1) v.val := rfl

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact