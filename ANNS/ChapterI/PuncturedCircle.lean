module

public import ANNS.ChapterI.SphereCaps
public import Mathlib.Analysis.Complex.Circle

/-! # ANNS I.8.57: the circle with one point removed is connected

Stereographic projection gives a homeomorphism from any punctured unit
sphere to the orthogonal hyperplane. The result for the actual complex
unit circle is a specialization; in fact the complement is contractible.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped InnerProductSpace

namespace ANNS.Spheres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def puncturedSphereHomeomorph (v : sphere (0 : E) 1) :
    ↥({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ v.val)ᗮ :=
  (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans (Homeomorph.Set.univ _)

theorem punctured_contractible (v : sphere (0 : E) 1) :
    ContractibleSpace ↥({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (puncturedSphereHomeomorph v).contractibleSpace

theorem punctured_connected (v : sphere (0 : E) 1) :
    ConnectedSpace ↥({v}ᶜ : Set (sphere (0 : E) 1)) := by
  let := punctured_contractible v
  infer_instance

theorem circle_complement_connected (z : Circle) : ConnectedSpace ↥({z}ᶜ : Set Circle) :=
  punctured_connected z

theorem circle_complement_contractible (z : Circle) : ContractibleSpace ↥({z}ᶜ : Set Circle) :=
  punctured_contractible z

end ANNS.Spheres
