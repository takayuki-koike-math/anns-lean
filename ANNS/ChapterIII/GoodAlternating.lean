module

public import ANNS.ChapterIII.OperatorCoefficients

/-! # ANNS p.404. Holomorphic dependence of algebraic alternating expressions and determinants. -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]

theorem good_sum {u : X → ι → E} (h : ∀ i, A.Good (fun z ↦ u z i) x) :
    A.Good (fun z ↦ ∑ i, u z i) x := by
  let e := (A.chart x).e
  have he := Finset.analyticAt_sum (𝕜 := ℂ) (f := fun i z ↦ u (e.symm z) i)
    (c := e x) Finset.univ (fun i _ ↦ h i)
  rw [show (∑ i,fun z ↦ u (e.symm z) i) = (fun z ↦ ∑ i,u (e.symm z) i) from
    funext fun _ ↦ Finset.sum_apply _ _ _] at he
  exact he

theorem good_prod {u : X → ι → ℂ} (h : ∀ i, A.Good (fun z ↦ u z i) x) :
    A.Good (fun z ↦ ∏ i, u z i) x := by
  let e := (A.chart x).e
  have he := Finset.analyticAt_prod (𝕜 := ℂ) (f := fun i z ↦ u (e.symm z) i)
    (c := e x) Finset.univ (fun i _ ↦ h i)
  rw [show (∏ i,fun z ↦ u (e.symm z) i) = (fun z ↦ ∏ i,u (e.symm z) i) from
    funext fun _ ↦ Finset.prod_apply _ _ _] at he
  exact he

theorem good_alternating (a : H n [⋀^Fin k]→ₗ[ℂ] E) {u : X → Fin k → H n}
    (h : ∀ i, A.Good (fun z ↦ u z i) x) :
    A.Good (fun z ↦ a (u z)) x := by
  let G := fun z i j ↦ u z i j • Pi.basisFun ℂ (Fin n) j
  have he (z : X) : u z = fun i ↦ ∑ j, G z i j := by
    funext i
    exact ((Pi.basisFun ℂ (Fin n)).sum_repr (u z i)).symm
  have eq (z : X) : a (u z) = ∑ f : Fin k → Fin n,
      (∏ i, u z i (f i)) • a (Pi.basisFun ℂ (Fin n) ∘ f) := by
    refine (congrArg a (he z)).trans ((a.map_sum (G z)).trans ?_)
    exact Finset.sum_congr rfl fun f _ ↦ a.map_smul_univ
      (fun i ↦ u z i (f i)) (Pi.basisFun ℂ (Fin n) ∘ f)
  simp_rw [eq]
  exact good_sum fun f ↦ (good_prod fun i ↦ good_pi.mp (h i) (f i)).smul (good_const _)

theorem good_det {B : X → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, A.Good (fun z ↦ B z i j) x) :
    A.Good (fun z ↦ (B z).det) x :=
  good_alternating (u := fun z ↦ B z) Matrix.detRowAlternating
    (fun i ↦ good_pi.mpr (h i))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
