module

public import ANNS.ChapterI.CubeMeasureCoordinates
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # The recursive cube coordinates preserve Lebesgue measure and orientation

The ordered recursive frame maps to the usual coordinate basis. Product
measure preservation follows from mathlib's finite-coordinate splitting,
so it uses the standard volume normalization in every dimension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory

namespace ANNS.CompactCube

theorem coordinates_frame : ∀ (n : ℕ) (i : Fin n),coordinates n (frame n i)=Pi.single i 1
  | 0,i => Fin.elim0 i
  | n+1,i => by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · change (1 : ℝ)=(Pi.single (0 : Fin (n+1)) 1 : Fin (n+1) → ℝ) 0
        simp
      · change coordinates n (0 : Model n) j=(Pi.single (0 : Fin (n+1)) 1 : Fin (n+1) → ℝ) j.succ
        rw [map_zero]
        simp
    · funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · change (0 : ℝ)=(Pi.single i.succ 1 : Fin (n+1) → ℝ) 0
        simp
      · change coordinates n (frame n i) j=(Pi.single i.succ 1 : Fin (n+1) → ℝ) j.succ
        rw [coordinates_frame]
        simp [Pi.single_apply]

def orientedBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Model n) :=
  (Pi.basisFun ℝ (Fin n)).map (coordinates n).symm

theorem orientedBasis_apply (n : ℕ) (i : Fin n) : orientedBasis n i=frame n i := by
  apply (coordinates n).injective
  simp [orientedBasis,coordinates_frame,Pi.basisFun_apply]

theorem coordinates_measurePreserving : ∀ n,MeasurePreserving (coordinateEquiv n)
  | 0 => ⟨measurable_id,Measure.map_id⟩
  | n+1 => by
    let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm
    have he : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm _
    have hid : MeasurePreserving (id : ℝ → ℝ) := ⟨measurable_id,Measure.map_id⟩
    have hp := hid.prod (coordinates_measurePreserving n)
    have h := he.comp hp
    have hfun : (fun x : ℝ × Model n ↦ coordinateEquiv (n+1) x)=e ∘ Prod.map id (coordinateEquiv n) := by
      funext x j
      change Matrix.vecCons x.1 (coordinates n x.2) j=
        Fin.insertNth (α := fun _ : Fin (n+1) ↦ ℝ) 0 x.1 (coordinateEquiv n x.2) j
      simp only [Fin.insertNth_zero']
      rfl
    change MeasurePreserving (fun x : ℝ × Model n ↦ coordinateEquiv (n+1) x)
      ((volume : Measure ℝ).prod (volume : Measure (Model n))) volume
    rw [hfun]
    exact h

end ANNS.CompactCube
