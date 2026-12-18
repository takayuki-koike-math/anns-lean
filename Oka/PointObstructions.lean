module

public import Oka.DiscreteBoundary

/-! Use one marked point to remove the constant ambiguity in the obstruction map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Remmert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {E : Set X} {p : X} {U V W : Opens X}
open Cartan Serre Remmert
variable {D : Set X}


def normalized (p : X) (D : Set X) : (D → ℂ) →ₗ[ℂ] (↥(insert p D) → ℂ) where
  toFun f x := if h : x.val ∈ D then f ⟨x.val,h⟩ else 0
  map_add' f g := by
    funext x
    by_cases h : x.val ∈ D <;> simp [h]
  map_smul' z f := by
    funext x
    by_cases h : x.val ∈ D <;> simp [h]

omit [TopologicalSpace X] in
theorem normalized_center (hp : p ∉ D) (f : D → ℂ) :
    normalized p D f ⟨p,mem_insert p D⟩ = 0 := dite_eq_right hp

omit [TopologicalSpace X] in
theorem normalized_at (p : X) (f : D → ℂ) (x : D) :
    normalized p D f ⟨x.val,mem_insert_of_mem p x.property⟩ = f x :=
  dite_eq_left x.property

def obstructions (a : Atlas A) (h : Isolated (insert p D)) :
    let _ := complexModule a.scalars (A.vanishingIdeal (insert p D)) 1
    (D → ℂ) →ₗ[ℂ] (under (A.vanishingIdeal (insert p D))).H 1 :=
  let _ := complexModule a.scalars (A.vanishingIdeal (insert p D)) 1
  (obstruction a h).comp (normalized p D)

theorem obstructions_injective (a : Atlas A) (h : Isolated (insert p D))
    (hp : p ∉ D) (hc : ∀ s : A.Global, ∀ x y, A.val s x = A.val s y) :
    Function.Injective (obstructions a h) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨s,hs⟩ := (obstruction_zero a h (normalized p D f)).mp hf
  funext x
  exact (normalized_at p f x).symm.trans ((hs _).symm.trans
    ((hc s x p).trans ((hs _).trans (normalized_center hp f))))

theorem obstructions_surjective (a : Atlas A) (h : Isolated (insert p D))
    (hp : p ∉ D) (hv : Subsingleton ((under A.unit).H 1)) :
    Function.Surjective (obstructions a h) := by
  intro x
  obtain ⟨g,rfl⟩ := obstruction_surjective a h hv x
  let u : ↥(insert p D) := ⟨p,mem_insert p D⟩
  let f (t : D) := g ⟨t.val,mem_insert_of_mem p t.property⟩ - g u
  refine ⟨f,Eq.symm ?_⟩
  change obstruction a h g = obstruction a h (normalized p D f)
  rw [← sub_eq_zero,← map_sub,obstruction_zero]
  refine ⟨a.scalars (g u),fun t => ?_⟩
  change A.ev ⟨t.val,trivial⟩ (a.scalars _) = g t - normalized p D f t
  rw [a.ev_scalars]
  rcases t with ⟨z,hz⟩
  rcases hz with rfl|hz
  · rw [normalized_center hp,sub_zero]
  · rw [normalized_at p f ⟨z,hz⟩]
    exact (sub_sub_cancel _ _).symm

end Oka.Grauert.Remmert
