import ANNS.ChapterIII.ValuedForms

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open HolBundle Bidegree Bidegree.WithFrame

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

variable (E : Object A m) (U : Opens X) (p q : ℕ)

example (v : E.data.Form U p q) (a : E.data.Display) (h : a.base ≤ U) (i : Fin m) :
    (E.data.dbar U p q v).val ⟨a,h⟩ i = onForms a.domain .anti (v.val ⟨a,h⟩ i) :=
  E.data.formula_145 v a h i

example (v : E.data.Form U p q) : E.data.dbar U p (q+1) (E.data.dbar U p q v) = 0 :=
  E.data.dbar_square v

example : E.data.dolbeault p q ≫ E.data.dolbeault p (q+1) = 0 :=
  E.data.dolbeault_square p q

open Exponential in
example : change 1 (exterior plane 1 (value (-1))) ≠ exterior plane 1 (value 0) :=
  mini_exercise_2_17_ii.2.2.2.1

example : E.data.sectionSheaf ≅ kernel (E.data.dolbeault 0 0) :=
  E.data.holomorphicKernel

example (h : A.Pure n) :
    (Tangent.valued h p E).data.HolSections U ≃ₗ[ℂ] ↥(LinearMap.ker (E.data.dbar U p 0)) :=
  Tangent.omegaKernel h p E U

example (h : A.Pure n) :
    (Tangent.valued h p E).data.sectionSheaf ≅ kernel (E.data.dolbeault p 0) :=
  Tangent.omegaKernelIso h p E

example (h : A.Pure n) :
    LinearMap.range ((Tangent.omegaEncoding h p E).toForm U) =
      LinearMap.ker (E.data.dbar U p 0) :=
  Tangent.omega_exact h p E U
