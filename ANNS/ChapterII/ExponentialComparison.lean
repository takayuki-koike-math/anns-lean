module

public import ANNS.ChapterII.ContinuousChernClass
public import ANNS.ChapterII.TransitionSheaf

/-! # ANNS II.3.86. The diagram of exponential sequences in Mini-Exercise II.3.88 -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace ExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {n : ℕ}

open ANNS.LineClass Transition OrderedCech.TopologicalComparison

open ANNS.AlgebraicTopology SimplicialStars

def lcToContinuous (X : TopCat.{0}) (B : Type) [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] : GX X B ⟶ (continuousValues X B).sheaf :=
  (locallyConstant X B).map (continuousValues X B) (AddMonoidHom.id B)
    (fun hf ↦ IsLocallyConstant.continuous hf)

def inclusionDiagram (X : TopCat.{0}) : localExp X ⟶ sequence X :=
  ShortComplex.homMk (𝟙 (GX X ℤ)) (lcToContinuous X ℂ) (lcToContinuous X UnitGroup) (by
    ext U x
    apply Subtype.ext
    funext p
    change (x.val p : ℂ) = x.val p • (1 : ℂ)
    rw [zsmul_eq_mul,mul_one]) rfl

theorem exp_naturality [T2Space X] [ParacompactSpace X] (n : ℕ)
    (y : Hs (GX X UnitGroup) (n+1)) :
    deltaExp X n (Sheaf.H.map (lcToContinuous X UnitGroup) (n+1) y) =
      connectingS (localExp_exact X) (n+1) y := by
  have h := Sheaf.H.δ_naturality (n+1) (n+2) rfl (localExp_exact X) (sequence_exact X)
    (inclusionDiagram X) y
  exact h.trans (Comparison.map_id _)

theorem mini_exercise_3_88_diagram [ConnectedSpace X]
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]
    (h : Triangulable X) (y : Hs (GX X UnitGroup) 1) :
    Sheaf.H.map (lcToContinuous X UnitGroup) 1 y = 0 := by
  obtain ⟨_,⟨T⟩⟩ := h
  let := metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : Subsingleton (Hs (sequence X).X₂ 1) := subsingleton_of_forall_eq 0
    (fun z ↦ scalar_acyclic (n := 0) (X := X) z)
  exact exponential_comparison ⟨_,⟨T⟩⟩ (sequence_exact X) (inclusionDiagram X) y

end ExponentialSequence

end ANNS.ChapterII
