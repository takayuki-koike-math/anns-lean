module

public import ANNS.ChapterIII.FormEntries

/-! # ANNS III.2.17. Pointwise transition formula and restriction to a smaller open. -/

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

namespace Display

variable {P} (a b c : P.Display)

open Jacobian

def atPoint (x : X) (v : Column a.domain r) (i : Fin r) :=
  evaluate a.domain (a.e x) (v i)

theorem ext {v w : Column a.domain r}
    (he : ∀ x ∈ a.base, ∀ i, a.atPoint x v i = a.atPoint x w i) : v = w := by
  funext i
  apply Bidegree.evaluate_ext
  intro y hy
  have h := he _ (a.from_domain hy) i
  rwa [atPoint,atPoint,a.e.right_inv hy.1] at h

theorem at_transform (h : a.base ≤ b.base) (v : Column b.domain r) (i : Fin r)
    (hx : x ∈ a.base) :
    a.atPoint x (a.transform b h v) i = ∑ j, a.coefficient b i j x •
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (b.atPoint x v j) := by
  rw [atPoint,transform,eval_act _ _ _ _ (a.to_domain hx)]
  apply Finset.sum_congr rfl
  intro j _
  rw [(a.entries_eq b h i j (a.to_domain hx)).eq_of_nhds,coords,Function.comp_apply,Function.comp_apply,
    a.e.left_inv (a.source hx)]
  rfl

theorem coords_self (hx : x ∈ a.base) : Jacobian.hol (a.coords a) (a.e x) = 1 := by
  have he : a.coords a =ᶠ[𝓝 (a.e x)] id :=
    (a.e.open_target.eventually_mem (a.to_domain hx).1).mono fun _ hy ↦ a.e.right_inv hy
  rw [Jacobian.hol,he.fderiv_eq,← hol_id (a.e x)]
  rfl

theorem at_cut (U : Opens X) (hx : x ∈ (a.cut U).base)
    (v : Column a.domain r) (i : Fin r) :
    (a.cut U).atPoint x ((a.cut U).transform a (a.cut_le U) v) i =
      a.atPoint x v i := by
  rw [at_transform _ _ _ _ _ hx]
  change (∑ j, a.coefficient a i j x •
    Bidegree.back (Jacobian.hol (a.coords a) (a.e x)) (a.atPoint x v j)) = _
  simp only [coefficient,a.frame.read_write (a.valid hx.1),
    a.coords_self hx.1,back_one]
  simp [Pi.single_apply]

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
