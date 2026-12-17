module

public import ANNS.ChapterIII.NormalizedCutoffs
public import ANNS.ChapterIII.RealFormSheaf

/-! # ANNS III.2.22. Pointwise weighted means of local real forms -/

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

namespace Cutoffs

variable {P} {ι : Type} {Q : ι → Opens X} (w : P.Cutoffs Q)

variable {D : ι → Opens X} (s : ∀ i, P.RealForms (D i) k)

theorem cover (x : X) (j : ι × P.Display) (hj : j ∈ w.ref.fintsupport x) :
    x ∈ Q j.1 :=
  (w.sub j ((w.ref.mem_fintsupport_iff x j).mp hj)).1

theorem in_cover (x : X) (j : ι × P.Display) (hj : j ∈ w.ref.finsupport x) :
    x ∈ Q j.1 :=
  w.cover x j (w.ref.finsupport_subset_fintsupport x hj)

def average : P.RealValues := fun a x ↦
  ∑ j ∈ w.ref.finsupport x, (w.normWeight j x : ℂ) • realAt (s j.1) a x

theorem average_local (a : P.Display) (x : X) :
    ∀ᶠ y in 𝓝 x, w.average s a y =
      ∑ j ∈ w.ref.fintsupport x, (w.normWeight j y : ℂ) • realAt (s j.1) a y := by
  filter_upwards [w.ref.eventually_finsupport_subset x] with y hy
  refine Finset.sum_subset hy ?_
  intro j _ hj
  rw [w.vanish j y hj,Complex.ofReal_zero,zero_smul]

theorem average_pure (a : P.Display) (hx : x ∈ a.base)
    (h : ∀ i, x ∈ Q i → x ∈ D i) : PureDegree k (w.average s a x) := by
  intro p q he J K
  rw [average,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [map_smul]
  exact (congrArg ((w.normWeight j x : ℂ) • ·)
    (realAt_pure (s j.1) a hx (h _ (w.in_cover _ j hj)) p q he J K)).trans (smul_zero _)

theorem average_real (a : P.Display) (x : X) :
    barAlg a.dim (w.average s a x) = w.average s a x := by
  rw [average,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [barAlg_smul,Complex.conj_ofReal,realAt_bar]

theorem average_coords (a b : P.Display) (e : a.base ≤ b.base)
    (hx : x ∈ a.base) (h : ∀ i, x ∈ Q i → x ∈ D i) :
    w.average s a x =
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (w.average s b x) := by
  rw [average,average,map_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [map_smul,realAt_coords (s j.1) a b e hx (h _ (w.in_cover _ j hj))]

end Cutoffs


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
