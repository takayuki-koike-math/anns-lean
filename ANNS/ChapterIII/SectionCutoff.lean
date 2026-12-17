module

public import ANNS.ChapterIII.AveragedSections

/-! # ANNS III.2.25. Cutting a global section according to a two-set open cover -/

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

namespace Cutoffs

variable {P} {Q : Fin 2 → Opens X} (w : P.Cutoffs Q)

def piece (v : P.RealForms ⊤ k) (i : Fin 2) : P.RealForms ⊤ k :=
  w.combine (U := ⊤) (D := fun _ ↦ ⊤) (fun j ↦ if j = i then v else 0) (fun _ ↦ le_top)

theorem piece_at (v : P.RealForms ⊤ k) (i : Fin 2) (a : P.Display) (hx : x ∈ a.base) :
    realAt (w.piece v i) a x = ∑ j ∈ w.ref.finsupport x, (w.normWeight j x : ℂ) •
      realAt (if j.1 = i then v else 0) a x :=
  w.combine_eq (U := ⊤) (D := fun _ ↦ ⊤) (k := k)
    (fun j ↦ if j = i then v else 0) (fun _ ↦ le_top) a hx trivial

theorem piece_zero (v : P.RealForms ⊤ k) (i : Fin 2) (a : P.Display)
    (hx : x ∈ a.base) (hi : x ∉ Q i) : realAt (w.piece v i) a x = 0 := by
  rw [w.piece_at v i a hx]
  apply Finset.sum_eq_zero
  intro j hj
  rw [ite_eq_right (show j.1 ≠ i from fun h ↦ hi (h ▸ w.in_cover x j hj)),
    show realAt (0 : P.RealForms ⊤ k) a x = 0 from
      map_zero (evaluate (a.cut ⊤).domain (a.e x)),smul_zero]

theorem pieces (v : P.RealForms ⊤ k) : w.piece v 0 + w.piece v 1 = v := by
  apply real_ext
  intro a x ha _
  rw [show realAt (w.piece v 0 + w.piece v 1) a x =
    realAt (w.piece v 0) a x + realAt (w.piece v 1) a x from
      map_add (evaluate (a.cut ⊤).domain (a.e x)) _ _,w.piece_at _ _ _ ha,
    w.piece_at _ _ _ ha,← Finset.sum_add_distrib]
  have h0 : realAt (0 : P.RealForms ⊤ k) a x = 0 :=
    map_zero (evaluate (a.cut ⊤).domain (a.e x))
  refine (Finset.sum_congr rfl (g := fun j ↦ (w.normWeight j x : ℂ) • realAt v a x) ?_).trans ?_
  · rintro ⟨j,b⟩ _
    fin_cases j <;> simp [h0]
  rw [← Finset.sum_smul,← Complex.ofReal_sum,w.total,Complex.ofReal_one,one_smul]

end Cutoffs

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
