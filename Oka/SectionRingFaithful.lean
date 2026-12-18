module

public import Oka.SectionRingPointIdeal
public import Oka.SectionRingAffine
public import Oka.AnalyticSpaceUnramifiedCriterion
public import Oka.ForsterSteinCriterion

/-! Global functions detect maps to arbitrary Stein targets, without a uniform embedding dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

open IsLocalRing Coordinates

theorem eval_injective (H : IsStein X.A) :
    Function.Injective (eval (X := X)) := by
  intro p q e
  by_contra ne
  obtain ⟨s,u⟩ := ((Forster.stein_iff X).mp H).2 p q ne
  exact u ((eval_eq p s).symm.trans ((DFunLike.congr_fun e s).trans (eval_eq q s)))

theorem coordinates_at (H : IsStein X.A) (x : X) :
    ∃ (n : ℕ) (f : X ⟶ space (Fin n)), UnramifiedAt f x := by
  obtain ⟨n,s,t⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (vanishing_fg H x)
  have l : Ideal.span (Set.range s) = vanishing x := t
  refine ⟨n,morphism (X := X) s,?_⟩
  let f : X ⟶ space (Fin n) := morphism s
  unfold UnramifiedAt
  rw [← vanishing_stalk H x,← l,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  change global X.R x (s i) ∈ Ideal.map (f.stalkMap x) _
  rw [← morphism_axes (X := X) s x i]
  apply Ideal.mem_map_of_mem
  apply (maximal_iff (X := space (Fin n)) (f.base x) _).mpr
  rw [← f.residue]
  change X.residue x ((morphism s).stalkMap x (axis (base s x) i)) = 0
  rw [morphism_axes]
  exact (show s i ∈ vanishing x from l ▸ Ideal.subset_span (Set.mem_range_self i))

theorem injective (H : IsStein Y.A) (X : AnalyticSpace) :
    Function.Injective (fun f : X ⟶ Y => map f) := by
  intro f g e
  have t (x : X) : f.base x = g.base x := by
    apply eval_injective H
    ext s
    exact (eval_map f s x).symm.trans
      ((congrArg (eval x) (DFunLike.congr_fun e s)).trans (eval_map g s x))
  apply PointData.hom_ext
  intro x
  obtain ⟨n,j,h⟩ := coordinates_at H (g.base x)
  apply h.cancel (t x) rfl
  apply (affine_bijective X _).injective
  change map (f ≫ j) = map (g ≫ j)
  rw [map_comp,map_comp]
  exact congrArg (fun a : Obj Y →ₐ[ℂ] Obj X => a.comp (map j)) e
end Oka.Grauert.AnalyticSpace.SectionRing
