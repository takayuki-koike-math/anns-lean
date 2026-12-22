module

public import ANNS.ChapterIII.ComplexManifold
public import ANNS.ChapterI.AdditiveCoveringManifold
public import ANNS.ChapterI.FiniteProductCovering
public import Mathlib.Topology.Covering.AddCircle

/-! # ANNS III.2.190. The actual skew quotient of complex two-space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}

abbrev Circle := AddCircle (1:ℝ)
abbrev T := Fin 4 → Circle

/-- Coordinates dual to the generators (1,0), (i,0), (iθ,1), (0,i). -/
def dual (θ : ℝ) : H 2 ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ![(z 0).re,(z 0).im - θ * (z 1).re,(z 1).re,(z 1).im]
      invFun := fun r => ![⟨r 0,r 1 + θ * r 2⟩,⟨r 2,r 3⟩]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := by
        intro t x
        ext i
        fin_cases i <;> simp
        ring
      left_inv := by
        intro x
        ext i
        fin_cases i <;> simp
      right_inv := by
        intro r
        ext i
        fin_cases i <;> simp }

def πθ (θ : ℝ) : H 2 →+ T where
  toFun z i := (dual θ z i : Circle)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem coords (θ : ℝ) (z : H 2) (i : Fin 4) :
    πθ θ z i = (dual θ z i : Circle) := rfl

def cover (θ : ℝ) : AdditiveCovering (H 2) T where
  projection := πθ θ
  local_homeomorph :=
    (AlgebraicTopology.isCoveringMap_pi (fun _ : Fin 4 => ((↑) : ℝ → AddCircle (1:ℝ)))
      (fun _ => AddCircle.isCoveringMap_coe (1:ℝ))).isLocalHomeomorph.comp
        (dual θ).toHomeomorph.isLocalHomeomorph
  surjective := by
    intro u
    choose t ht using fun i => QuotientAddGroup.mk_surjective (u i)
    refine ⟨(dual θ).symm t,?_⟩
    ext i
    rw [coords,ContinuousLinearEquiv.apply_symm_apply]
    exact ht i

def deck (θ : ℝ) (k : Fin 4 → ℤ) : H 2 :=
  ![(k 0 : ℂ) + Complex.I * ((k 1 : ℂ) + θ * (k 2 : ℂ)), (k 2 : ℂ) + Complex.I * (k 3 : ℂ)]

theorem dual_deck (θ : ℝ) (k : Fin 4 → ℤ) : dual θ (deck θ k) = fun i => (k i : ℝ) := by
  ext i
  fin_cases i <;> simp [deck,dual]

theorem period_iff (θ : ℝ) (z : H 2) :
    πθ θ z = 0 ↔ ∃ k, z = deck θ k := by
  constructor
  · intro h
    have e (i : Fin 4) : ∃ l : ℤ, dual θ z i = l := by
      have j := congrFun h i
      rw [coords,Pi.zero_apply,AddCircle.coe_eq_zero_iff] at j
      simpa [eq_comm] using j
    choose k hk using e
    exact ⟨k,(dual θ).injective (by rw [dual_deck];exact funext hk)⟩
  · rintro ⟨k,rfl⟩
    ext i
    rw [coords,dual_deck,Pi.zero_apply,AddCircle.coe_eq_zero_iff]
    exact ⟨k i,by simp⟩

theorem fibers (θ : ℝ) (z w : H 2) :
    πθ θ z = πθ θ w ↔ ∃ k, z = w + deck θ k := by
  rw [← sub_eq_zero,← map_sub,period_iff]
  exact exists_congr fun k => by rw [sub_eq_iff_eq_add,add_comm]

end ANNS.ChapterIII.GrauertTorus

