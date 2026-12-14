module

public import ANNS.ChapterI.SingularHomology
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Tactic

/-! # The geometric reduction in ANNS I.7.18

The Appendix's polar-coordinate alternative gives a homotopy equivalence
between a punctured real normed space and its unit sphere. A homeomorphism
of vector spaces can first be recentered and then restricted to the complements
of zero. The final dimension-invariance step still requires sphere homology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric ContinuousMap CategoryTheory

namespace ANNS.Spheres

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Appendix's polar-coordinate proof, valid even without finite dimension. -/
def puncturedHomotopyEquiv : ({0}ᶜ : Set E) ≃ₕ sphere (0 : E) 1 := by
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1,zero_lt_one⟩
  exact (homeomorphUnitSphereProd E).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)

/-- The homotopy equivalence induces the actual singular-homology isomorphism. -/
def puncturedHomologyIso (q : ℕ) :
    AlgebraicTopology.IntegralSingularHomology ({0}ᶜ : Set E) q ≅
      AlgebraicTopology.IntegralSingularHomology (sphere (0 : E) 1) q :=
  AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv (puncturedHomotopyEquiv E) _ q

variable {E}
variable {F : Type*} [NormedAddCommGroup F]

/-- Translate the target so a given homeomorphism sends zero to zero. -/
def recenter (h : E ≃ₜ F) : E ≃ₜ F := h.trans (Homeomorph.addRight (-h 0))

omit [NormedSpace ℝ E] in
@[simp] theorem recenter_apply (h : E ≃ₜ F) (x : E) : recenter h x = h x - h 0 := by
  simp [recenter,sub_eq_add_neg]

omit [NormedSpace ℝ E] in
@[simp] theorem recenter_zero (h : E ≃ₜ F) : recenter h 0 = 0 := by simp

omit [NormedSpace ℝ E] in
/-- A recentered homeomorphism restricts to the actual punctured spaces. -/
def puncturedHomeomorph (h : E ≃ₜ F) : ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set F) :=
  (recenter h).subtype (fun x ↦ by
    simp only [mem_compl_iff,mem_singleton_iff,recenter_apply,sub_eq_zero]
    exact not_congr h.injective.eq_iff.symm)

end ANNS.Spheres
