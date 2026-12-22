module

public import ANNSUedaBridge.HermanTraceTails

/-! # ANNS III.3.11. Concatenation of finite orbit segments with height control. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
structure Leg (G : ℂ → ℂ) (t : ℝ) (z w : ℂ) (k : ℕ) : Prop where
  stay : ∀ i ≤ k, G^[i] z ∈ band t
  stop : G^[k] z = w

theorem Leg.nil (u : z ∈ band t) : Leg G t z z 0 :=
  ⟨fun i h => by rw [Nat.eq_zero_of_le_zero h]; exact u,rfl⟩

theorem Leg.single (u : z ∈ band t) (v : w ∈ band t) (e : G z = w) : Leg G t z w 1 := by
  refine ⟨?_,by simpa using e⟩
  intro i l
  interval_cases i
  · exact u
  simpa [e] using v

theorem Leg.append (a : Leg G t z w k) (b : Leg G t w x n) : Leg G t z x (k+n) := by
  refine ⟨?_,?_⟩
  · intro i h
    rcases le_or_gt i k with v|v
    · exact a.stay _ v
    rw [show i = i-k+k by omega,iterate_add_apply,a.stop]
    exact b.stay _ (by omega)
  rw [add_comm,iterate_add_apply,a.stop,b.stop]

theorem Leg.translate (a : Leg G t z w k) (v : BandLift W G r) (l : t ≤ r) (e : ℤ) :
    Leg G t (z+e) (w+e) k := by
  refine ⟨?_,?_⟩
  · intro i h
    rw [v.iterate_shift e l a.stay h]
    simpa only [ofReal_intCast] using shifted (a.stay i h) (e:ℝ)
  rw [v.iterate_shift e l a.stay le_rfl,a.stop]
end Herman
end
end ANNS.ChapterIII.Dynamics
