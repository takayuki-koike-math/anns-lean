module

public import ANNS.ChapterIII.RealPullMap

/-! # ANNS III.2.22. Pullback commutes with restriction and the exterior derivative -/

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

variable {X Y : TopCat.{0}}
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

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable {B : Atlas Y} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation B W s)
    {F : Y ⟶ X} (hF : B.Regular A F) {y : Y}

open Comparison.BaseMap PullForms

theorem pullReal_res (e : T ≤ U) (v : P.RealForms U k) :
    P.pullReal Q hF T k (P.realRes k e v) =
      Q.realRes k (BaseMap.mono F e) (P.pullReal Q hF U k v) := by
  apply real_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := P.displays_cover (F y)
  rw [P.pullReal_at Q hF _ a b ha hb hy,realAt_smaller v b e hb hy,
    realAt_smaller _ _ _ ha hy,P.pullReal_at Q hF _ a b ha hb (e hy)]

theorem pullReal_coord (v : P.RealForms U k) (a : Q.Inside (pre F U))
    (b : P.Inside U) (e : MapsTo F a.val.base b.val.base) :
    (P.pullReal Q hF U k v).val a = expression hF v a.val b e := by
  apply Bidegree.evaluate_ext
  intro z hz
  have ha := a.val.from_domain hz
  have h := P.pullValue_at Q hF v a.val ha (a.property ha)
  rw [real_read _ _ a.property ha,a.val.e.right_inv hz.1] at h
  exact h.trans (expression_coord hF v a.val b e hz).symm

theorem realAt_cut {P : Presentation A V r} (v : P.RealForms U k)
    (a : P.Display) (hx : x ∈ a.base) (hu : x ∈ U) (ht : x ∈ T) :
    realAt v (a.cut T) x = realAt v a x := by
  rw [realAt_coords v _ a (a.cut_le T) ⟨hx,ht⟩ hu]
  change Bidegree.back (Jacobian.hol (a.coords a) (a.e x)) _ = _
  rw [a.coords_self hx,back_one]

theorem pullReal_d (v : P.RealForms U k) :
    P.pullReal Q hF U (k+1) (P.realD U k v) =
      Q.realD (pre F U) k (P.pullReal Q hF U k v) := by
  apply real_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := inside_of_mem P (show F y ∈ U from hy)
  let c : Q.Inside (pre F U) := ⟨a.cut (pre F b.val.base),
    (a.cut_in _).trans (BaseMap.mono F b.property)⟩
  have hc : y ∈ c.val.base := ⟨ha,hb⟩
  have h : y ∈ pre F b.val.base := hb
  rw [← realAt_cut _ a ha hy h,← realAt_cut (Q.realD _ _ _) a ha hy h,
    real_read _ c.val c.property hc,real_read _ c.val c.property hc,
    P.pullReal_coord Q hF _ c b (cut_maps F a b),Q.realD_apply,
    P.pullReal_coord Q hF _ c b (cut_maps F a b)]
  exact congrArg _ ((Display.along_substitution hF c.val b.val (cut_maps F a b)).pullForm_d _)


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
