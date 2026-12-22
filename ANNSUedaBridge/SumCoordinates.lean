module

public import ANNSUedaBridge.SumTopology

/-! # ANNS IV.1.28. Continuous projections and separatedness. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
namespace Sequence
variable (A : Sequence)

open scoped Sequence

def coord (i : ℕ) : A.SumSpace →ₗ[ℂ] A.E i := DirectSum.component ℂ ℕ A.E i

theorem coord_single (i j : ℕ) (b : A.E j) :
    A.coord i (A.single j b) = if h : j = i then h ▸ b else 0 :=
  DirectSum.component.of ℂ i j b

theorem continuous_coord (i : ℕ) : Continuous (A.coord i) := by
  apply (A.final_sum _).mpr
  intro j
  by_cases h : j = i
  · subst j
    apply (continuous_id : Continuous (fun x : A.E i => x)).congr
    intro x
    exact (by simp [LinearMap.comp_apply,A.coord_single])
  apply (continuous_const (y := (0 : A.E i))).congr
  intro x
  simp [LinearMap.comp_apply,A.coord_single,h]

theorem coord_ext {x y : A.SumSpace} (h : ∀ i,A.coord i x = A.coord i y) : x = y :=
  DirectSum.ext (β:=A.E) (x:=x) (y:=y) h

scoped instance sum_hausdorff [∀ i,T2Space (A.E i)] : T2Space A.SumSpace :=
  T2Space.of_injective_continuous (f:=fun x i => A.coord i x)
    (fun _ _ h => A.coord_ext (congrFun h)) (continuous_pi A.continuous_coord)

end Sequence

end
end ANNS.ChapterIV.JetTopology
