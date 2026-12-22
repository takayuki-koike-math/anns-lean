module

public import ANNSUedaBridge.WeldingPush

/-! # ANNS III.3.11. Compactly supported motion of a closed exterior. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}

/-- A homotopy supported in a fixed compact set. Points in the closed
exterior either stay put or move into the open exterior. At time one
every point of the prescribed set in the closed exterior has escaped. -/
structure Pushes (f : ℂ → ℂ) (U : Set ℂ) (H : unitInterval × ℂ → ℂ) : Prop where
  cont : Continuous H
  start : ∀ y, H (0,y) = y
  far : ∀ᶠ y in cocompact ℂ, ∀ t, H (t,y) = y
  direction : ∀ y ∉ domain f, ∀ t, H (t,y) = y ∨ H (t,y) ∉ filled f
  exit : ∀ y ∈ U, y ∉ domain f → H (1,y) ∉ filled f

variable {H L : unitInterval × ℂ → ℂ}

theorem Pushes.stays (p : Pushes f U H) (hy : y ∉ filled f) (t : unitInterval) :
    H (t,y) ∉ filled f := by
  rcases p.direction y (fun q => hy (image_mono ball_inside q)) t with b|b
  · rwa [b]
  exact b

theorem Pushes.id (f : ℂ → ℂ) : Pushes f ∅ Prod.snd :=
  ⟨continuous_snd,fun _ => rfl,Eventually.of_forall fun _ _ => rfl,
   fun _ _ _ => Or.inl rfl,fun _ hy => hy.elim⟩

theorem Pushes.mono (p : Pushes f U H) (h : V ⊆ U) : Pushes f V H :=
  {p with exit := fun y hy => p.exit y (h hy)}

theorem Pushes.union (p : Pushes f U H) (q : Pushes f V L) :
    Pushes f (U ∪ V) (fun w => L (w.1,H w)) := by
  refine ⟨q.cont.comp (continuous_fst.prodMk p.cont),fun y => ?_,?_,?_,?_⟩
  · rw [p.start,q.start]
  · filter_upwards [p.far,q.far] with y h i t
    rw [h,i]
  · intro y hy t
    rcases p.direction y hy t with b|b
    · rw [b];exact q.direction _ hy t
    exact Or.inr (q.stays b t)
  intro y h hy
  rcases p.direction y hy 1 with b|b
  · rcases h with h|h
    · exact q.stays (p.exit y h hy) _
    rw [b]
    exact q.exit y h hy
  exact q.stays b _

end Welding
end
end ANNS.ChapterIII.Dynamics
