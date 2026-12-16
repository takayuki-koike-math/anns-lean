module

public import Oka.SupportStalk

/-! Vanishing on one neighbourhood from elementwise vanishing for a finite type sheaf, over an arbitrary structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {p : X} {M : SheafOfModules.{0} R}


/-- Uniformize the germwise vanishing of sections by shrinking only once
for a finite generating system. -/
theorem off_of_germs (ht : M.IsFiniteType)
    (e : ∀ (U : Opens X), p ∈ U → ∀ s : Sec M U,
      ∃ (V : Opens X), p ∈ V ∧ ∃ i : V ≤ U, rst M i s = 0) :
    p ∉ moduleSupport M := by
  intro hs
  obtain ⟨U,hp,I,fi,g,h⟩ := generating ht p
  choose V hv k he using fun i => e U hp (g i)
  obtain ⟨W,j,hw,l⟩ := refine_all hp hv
  have hz (i : I) : rst M j (g i) = 0 :=
    (rst_rst M (l i) (k i) (g i)).symm.trans (by rw [he,rst_zero])
  apply hs
  refine ⟨W,hw,?_⟩
  intro T r s
  choose D m hd b hb using fun x : T => h.expand (r.trans j) s x x.property
  apply local_eq _ m (fun x hx => ⟨⟨x,hx⟩,hd ⟨x,hx⟩⟩)
  intro x
  rw [rst_zero,← hb]
  apply Finset.sum_eq_zero
  intro i _
  rw [← rst_rst M ((m x).trans r) j,hz,rst_zero,smul_zero]

end Oka.Grauert.Relative
