module

public import ANNS.ChapterI.SimplexAffineCoordinates

/-! # Smooth time parameters for simplicial homotopies

Any map of vertices to the two interval endpoints gives an affine time
function on the ambient integration simplex. Its restriction takes values
in the unit interval and respects every standard-simplex parameter map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Convexity
open scoped ContDiff

namespace ANNS.SimplexCurrents

variable {m n : ℕ}

def intervalParameter (f : Fin (n+1) → Fin 2) (y : Fin n → ℝ) : ℝ := parameterMap f y 0

theorem intervalParameter_smooth (f : Fin (n+1) → Fin 2) : ContDiff ℝ ∞ (intervalParameter f) :=
  (contDiff_pi.mp (parameterMap_smooth f)) (0 : Fin 1)

theorem intervalParameter_standard (f : Fin (n+1) → Fin 2) (w : StdSimplex ℝ (Fin (n+1))) :
    intervalParameter f (fromStandard n w).val=(w.map f).weights 1 := by
  change parameterMap f (fromStandard n w).val 0=_
  rw [parameterMap_standard]
  rfl

theorem intervalParameter_mem (f : Fin (n+1) → Fin 2) (x : simplex n) :
    intervalParameter f x.val ∈ Icc (0 : ℝ) 1 := by
  rw [← fromStandard_toStandard n x,intervalParameter_standard]
  exact ⟨(toStandard n x |>.map f).weights_nonneg 1,(toStandard n x |>.map f).weights_apply_le_one 1⟩

theorem intervalParameter_zero (x : simplex n) : intervalParameter (fun _ ↦ (0 : Fin 2)) x.val=0 := by
  rw [← fromStandard_toStandard n x,intervalParameter_standard,StdSimplex.map_const]
  simp

theorem intervalParameter_one (x : simplex n) : intervalParameter (fun _ ↦ (1 : Fin 2)) x.val=1 := by
  rw [← fromStandard_toStandard n x,intervalParameter_standard,StdSimplex.map_const]
  simp

theorem intervalParameter_natural (f : Fin (n+1) → Fin 2) (g : Fin (m+1) → Fin (n+1))
    (w : StdSimplex ℝ (Fin (m+1))) :
    intervalParameter (f ∘ g) (fromStandard m w).val=
      intervalParameter f (fromStandard n (w.map g)).val := by
  rw [intervalParameter_standard,intervalParameter_standard,StdSimplex.map_comp]

end ANNS.SimplexCurrents
