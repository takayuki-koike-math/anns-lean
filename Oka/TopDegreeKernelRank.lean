module

public import Oka.TopDegreeFree

/-! Off the support of the codomain the rank of a coherent kernel is bounded by that of the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open StalkModule Forster LocalRank

theorem reflect_power (v : A ⟶ B) (y : Y)
    (r : Function.Bijective (morph Y.scalars y v)) (n : ℕ)
    (x : G Y.scalars A y) (hx : morph Y.scalars y v x ∈ powers Y.T Y.scalars B y n) :
    x ∈ powers Y.T Y.scalars A y n := by
  let _ := ring Y.T y
  let _ := structureAt Y.scalars A y
  let _ := structureAt Y.scalars B y
  change morph Y.scalars y v x ∈ JetInterpolation.power Y.T Y.scalars B y n at hx
  have h : ∃ w ∈ JetInterpolation.power Y.T Y.scalars A y n, morph Y.scalars y v w =
      morph Y.scalars y v x := by
    refine Submodule.smul_induction_on (p := fun z => ∃ w ∈ JetInterpolation.power Y.T Y.scalars A y n,
      morph Y.scalars y v w = z) hx ?_ ?_
    · intro a ha b _
      obtain ⟨w,rfl⟩ := r.2 b
      exact ⟨a • w,Submodule.smul_mem_smul ha Submodule.mem_top,act_natural _ _ _ _ _⟩
    · rintro a b ⟨p,u,rfl⟩ ⟨q,t,rfl⟩
      exact ⟨p+q,Submodule.add_mem _ u t,map_add _ _ _⟩
  obtain ⟨w,i,j⟩ := h
  exact r.1 j ▸ i

theorem number_le_of_stalk (v : A ⟶ B) (y : Y) (b : Coherent Y.R B)
    (r : Function.Bijective (morph Y.scalars y v)) : number A y ≤ number B y := by
  let _ := fibre_finite b y
  refine LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (fibreMap v y) from ?_)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := (multiples Y.T Y.scalars A y).mkQ_surjective z
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr
    (reflect_power v y r 1 x ((Submodule.Quotient.mk_eq_zero _).mp hz))

theorem kernel_le (v : A ⟶ B) (a : Coherent Y.R A) {y : Y}
    (h : y ∉ moduleSupport B) : number (kernel v) y ≤ number A y := by
  apply number_le_of_stalk (kernel.ι v) y a
  refine ⟨ComplexStalk.injective _ _ _,fun x => ?_⟩
  exact (ComplexStalk.exact Y.scalars y (ShortComplex.exact_kernel v) x).mp
    ((Principal.off_stalk Y.scalars y h).elim _ _)
end Oka.Grauert.AnalyticSpace.TopDegree
