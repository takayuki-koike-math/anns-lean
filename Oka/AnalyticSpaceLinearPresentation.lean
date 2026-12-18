module

public import Oka.SubspaceWindow
public import Oka.AnalyticSpaceLinearForms

/-! A semilinear map out of a presented module exists for any prescribed generator values satisfying its relation matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace LinearSpace


theorem on_presentation {R A L I J : Type} [CommRing R] [CommRing A]
    [AddCommGroup L] [Module R L] [Fintype I]
    (φ : R →+* A) (x : I → L) (r : J → I → R)
    (h : Submodule.span R (range x) = ⊤)
    (k : LinearMap.ker (Fintype.linearCombination R x) = Submodule.span R (range r))
    (z : I → A) (w : ∀ j, ∑ i, φ (r j i) * z i = 0) :
    ∃ v : L →+ A, (∀ a t, v (a • t) = φ a * v t) ∧ ∀ i, v (x i) = z i := by
  let _ := φ.toAlgebra
  let p := Fintype.linearCombination R x
  let q := Fintype.linearCombination R z
  have e : Function.Surjective p := LinearMap.range_eq_top.mp
    ((Fintype.range_linearCombination R x).trans h)
  have l : LinearMap.ker p ≤ LinearMap.ker q := by
    rw [show LinearMap.ker p = _ from k]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (Fintype.linearCombination_apply R z (r j)).trans (w j)
  let a := LinearMap.liftOfSurjective (M₃ := A) e
  let v := a ⟨q,l⟩
  have b : v.comp p = q := congrArg Subtype.val (a.symm_apply_apply ⟨q,l⟩)
  refine ⟨v.toAddMonoidHom,fun u t => v.map_smul u t,fun i => ?_⟩
  have d : v (p (Pi.single i 1)) = q (Pi.single i 1) := LinearMap.congr_fun b _
  simp only [p,q,Fintype.linearCombination_apply_single,one_smul] at d
  exact d
end LinearSpace
end Oka.Grauert.AnalyticSpace
