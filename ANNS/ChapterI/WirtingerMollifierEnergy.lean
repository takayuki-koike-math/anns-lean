module

public import ANNS.ChapterI.ConcreteMollifiers
public import ANNS.ChapterI.WirtingerL2Energy

/-! # The same concrete smooth convolutions satisfy the d-bar energy identity

This identifies the derivative used for the closed weak graph and L2
convergence with the derivative in the actual Schwartz energy formula.
The statement is on complex Euclidean space, before periodic descent.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped SchwartzMap Laplacian

namespace ANNS.WirtingerMollifiers
open WeakWirtinger ConcreteMollifiers

theorem energy_derivative_eq {n : ℕ} (j : Fin n) (f : 𝓢(Space n,ℂ)) :
    WirtingerEnergy.dbar j f=derivative j f := by
  ext x
  rw [derivative_apply]
  rfl

theorem energy {n : ℕ} (f : 𝓢(Space n,ℂ)) :
    inner ℂ ((-Δ f).toLp 2 volume) (f.toLp 2 volume)=
      (4 : ℂ)*∑ j : Fin n,((‖(derivative j f).toLp 2 volume‖^2 : ℝ) : ℂ) := by
  simpa only [energy_derivative_eq] using WirtingerEnergy.energy_norm f

theorem concrete_energy {n : ℕ} {f : Space n → ℂ}
    (hf : MemLp f 2 volume) (hk : HasCompactSupport f) (k : ℕ) :
    inner ℂ ((-Δ (sequence (Space n) volume hf hk k)).toLp 2 volume)
      ((sequence (Space n) volume hf hk k).toLp 2 volume)=
      (4 : ℂ)*∑ j : Fin n,((‖(derivative j (sequence (Space n) volume hf hk k)).toLp 2 volume‖^2 : ℝ) : ℂ) :=
  energy _

end ANNS.WirtingerMollifiers
