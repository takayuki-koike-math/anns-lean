module

public import ANNS.ChapterII.SmoothExponential

/-! # ANNS II.3.87. Forgetting smoothness and equality of first Chern classes -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace SmoothExponentialSequence
open scoped ContDiff Manifold
open OrderedCech OrderedCech.Comparison ANNS.LineClass Transition OrderedCech.TopologicalComparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 960000

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : TopCat.{0})
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

def comparison : sequence E X ⟶ ExponentialSequence.sequence X :=
  ShortComplex.homMk (𝟙 (GX X ℤ)) (forgetScalars E X) (forgetUnits E X) rfl rfl

theorem boundary_forget (n : ℕ) (z : Hs (units E X) n) :
    connectingS (ExponentialSequence.sequence_exact X) n (Sheaf.H.map (forgetUnits E X) n z) =
      connectingS (sequence_exact E X) n z := by
  have h := Sheaf.H.δ_naturality n (n+1) rfl (sequence_exact E X)
    (ExponentialSequence.sequence_exact X) (comparison E X) z
  exact h.trans (Comparison.map_id _)

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

theorem exp_bijective (n : ℕ) :
    Function.Bijective (connectingS (sequence_exact E X) (n+1)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨y,rfl⟩ := connectingS_kernel (sequence_exact E X) z hz
    rw [scalar_acyclic E y,map_zero]
  · intro z
    exact Sheaf.H.longSequence_exact₁ (sequence_exact E X) z (scalar_acyclic E _) rfl

def deltaExp (n : ℕ) :
    Hs (units E X) (n+1) ≃+ Hs (GX X ℤ) (n+2) :=
  AddEquiv.ofBijective (connectingS (sequence_exact E X) (n+1)) (exp_bijective E X n)

theorem forget_bijective (n : ℕ) : Function.Bijective (Sheaf.H.map (forgetUnits E X) (n+1)) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have h := ExponentialSequence.exp_bijective X n
  constructor
  · intro y z e
    apply (exp_bijective E X n).1
    rw [← boundary_forget,← boundary_forget,e]
  · intro w
    obtain ⟨z,hz⟩ := (exp_bijective E X n).2
      (connectingS (ExponentialSequence.sequence_exact X) (n+1) w)
    exact ⟨z,h.1 ((boundary_forget E X _ z).trans hz)⟩

def example_3_87 : Hs (units E X) 1 ≃+ Hs (ExponentialSequence.units X) 1 :=
  AddEquiv.ofBijective (Sheaf.H.map (forgetUnits E X) 1) (forget_bijective E X 0)

theorem firstChern_forget (z : Hs (units E X) 1) :
    connectingS (ExponentialSequence.sequence_exact X) 1 (example_3_87 E X z) =
      deltaExp E X 0 z :=
  boundary_forget E X 1 z

end SmoothExponentialSequence

end ANNS.ChapterII
