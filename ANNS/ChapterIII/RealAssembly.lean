module

public import ANNS.ChapterIII.RealAtOverlap

/-! # ANNS III.2.22. Construction of real forms from smooth values in overlapping charts -/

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

open Bidegree.WithFrame.Connection

abbrev RealValues := ∀ a : P.Display, X → Bidegree.Alg a.dim

structure IsRealField (U : Opens X) (k : ℕ) (g : P.RealValues) : Prop where
  pure : ∀ (a : P.Display) x, x ∈ a.base → x ∈ U → PureDegree k (g a x)
  bar : ∀ (a : P.Display) x, x ∈ a.base → x ∈ U → barAlg a.dim (g a x) = g a x
  coords : ∀ (a b : P.Display), a.base ≤ b.base → ∀ x, x ∈ a.base → x ∈ U →
    g a x = Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (g b x)
  smooth : ∀ (a : P.Display) (z : H a.dim), z ∈ a.domain → a.e.symm z ∈ U →
    ∃ (W : Opens (H a.dim)) (w : Local W), z ∈ W ∧
      ∀ᶠ y in 𝓝 z, g a (a.e.symm y) = evaluate W y w

namespace IsRealField

variable {P} {g : P.RealValues} (h : P.IsRealField U k g)

include h in
theorem realize (a : P.Inside U) :
    ∃ v : Local a.val.domain, ∀ z ∈ a.val.domain,
      evaluate a.val.domain z v = g a.val (a.val.e.symm z) :=
  realize_local _ fun _ hz ↦ h.smooth _ _ hz (a.property (a.val.from_domain hz))

include h in
theorem assemble : ∃! v : P.RealForms U k,
    ∀ (a : P.Display) x, x ∈ a.base → x ∈ U → realAt v a x = g a x := by
  choose v hv using h.realize
  have he (a : P.Display) (ha : a.base ≤ U) (x : X) (hx : x ∈ a.base) :
      evaluate a.domain (a.e x) (v ⟨a,ha⟩) = g a x :=
    (hv ⟨a,ha⟩ _ (a.to_domain hx)).trans (congrArg (g a) (a.e.left_inv (a.source hx)))
  have hm : P.Glues v := by
    intro a b ha hb e
    apply Bidegree.evaluate_ext
    intro z hz
    have hx := a.from_domain hz
    refine (hv ⟨a,ha⟩ _ hz).trans ?_
    rw [h.coords a b e _ hx (ha hx),a.e.right_inv hz.1,← he b hb _ (e hx)]
    exact ((a.substitution b e).pullForm_apply _ hz).symm
  have ht : v ∈ P.RealForms U k := by
    refine ⟨hm,fun a ↦ ⟨total_of_pure ?_,Bidegree.evaluate_ext ?_⟩⟩
    · intro z hz
      rw [hv _ _ hz]
      exact h.pure _ _ (a.val.from_domain hz) (a.property (a.val.from_domain hz))
    · intro z hz
      refine (evaluate_bar z (v a)).trans ?_
      rw [hv a _ hz]
      exact h.bar _ _ (a.val.from_domain hz) (a.property (a.val.from_domain hz))
  have hw (a : P.Display) (x : X) (hx : x ∈ a.base) (hu : x ∈ U) :
      realAt (P := P) (k := k) (U := U) ⟨v,ht⟩ a x = g a x := by
    have ht := h.coords _ a (a.cut_le U) x ⟨hx,hu⟩ hu
    change _ = Bidegree.back (Jacobian.hol (a.coords a) (a.e x)) (g a x) at ht
    rw [a.coords_self hx,back_one] at ht
    exact (he _ (a.cut_in U) _ ⟨hx,hu⟩).trans ht
  exact ⟨⟨v,ht⟩,hw,fun _ hz ↦ real_ext fun a x hx hu ↦
    (hz a x hx hu).trans (hw a x hx hu).symm⟩

end IsRealField

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
