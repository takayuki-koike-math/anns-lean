module

public import ANNS.ChapterIII.FormOverlap

/-! # ANNS III.2.17. Realizing pointwise data with smooth local representatives as sections. -/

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

abbrev Values := ∀ a : P.Display, X → Fin r → Bidegree.Alg a.dim

structure SmoothValues (U : Opens X) (p q : ℕ) (g : P.Values) : Prop where
  degree : ∀ (a : P.Display) (x : X), x ∈ a.base → x ∈ U → ∀ i, ofType p q (g a x i)
  transform : ∀ (a b : P.Display) (x : X), x ∈ a.base → x ∈ b.base → x ∈ U → ∀ i,
    g a x i = ∑ j, a.coefficient b i j x •
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (g b x j)
  smooth : ∀ (a : P.Display) (i : Fin r) (z : H a.dim), z ∈ a.domain → a.e.symm z ∈ U →
    ∃ (W : Opens (H a.dim)) (w : WithFrame.Local W), z ∈ W ∧
      ∀ᶠ y in 𝓝 z, g a (a.e.symm y) i = Bidegree.evaluate W y w

namespace SmoothValues

variable {P} {g : P.Values} (h : P.SmoothValues U p q g)

include h in
theorem cut (a : P.Display) (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    g (a.cut U) x i = g a x i := by
  rw [h.transform (a.cut U) a _ ⟨hx,hu⟩ hx hu i]
  change (∑ j, a.coefficient a i j x • Bidegree.back (Jacobian.hol (a.coords a) (a.e x))
    (g a x j)) = _
  simp only [Display.coefficient,a.frame.read_write (a.valid hx),a.coords_self hx,back_one]
  simp [Pi.single_apply]

include h in
theorem realize (a : P.Inside U) (i : Fin r) :
    ∃ v : WithFrame.Local a.val.domain, ∀ z ∈ a.val.domain,
      Bidegree.evaluate a.val.domain z v = g a.val (a.val.e.symm z) i :=
  realize_local _ fun _ hz ↦ h.smooth _ i _ hz (a.property (a.val.from_domain hz))

include h in
theorem assemble : ∃! v : P.Form U p q,
    ∀ (a : P.Display) x, x ∈ a.base → x ∈ U → ∀ i, Form.point v a x i = g a x i := by
  choose v hv using h.realize
  have he (a : P.Display) (ha : a.base ≤ U) (x : X) (hx : x ∈ a.base) (i : Fin r) :
      a.atPoint x (v ⟨a,ha⟩) i = g a x i := by
    exact (hv ⟨a,ha⟩ i _ (a.to_domain hx)).trans
      (congrArg (fun y ↦ g a y i) (a.e.left_inv (a.source hx)))
  have hm : P.Matching v := by
    intro a b ha hb k
    apply a.ext
    intro x hx i
    rw [he _ _ _ hx,a.at_transform b k _ _ hx,h.transform a b x hx (k hx) (ha hx) i]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [he b hb x (k hx) j]
  have ht : P.ofDegree p q v := by
    intro a ha i
    apply type_of_evaluate
    intro y hy
    rw [hv ⟨a,ha⟩ i y hy]
    exact h.degree a _ (a.from_domain hy) (ha (a.from_domain hy)) i
  let w : P.Form U p q := ⟨v,hm,ht⟩
  have hw (a : P.Display) (x : X) (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
      Form.point w a x i = g a x i :=
    (he (a.cut U) (a.cut_in U) x ⟨hx,hu⟩ i).trans (h.cut a hx hu i)
  exact ⟨w,hw,fun _ hz ↦ Form.point_ext fun a x hx hu i ↦
    (hz a x hx hu i).trans (hw a x hx hu i).symm⟩

end SmoothValues

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
