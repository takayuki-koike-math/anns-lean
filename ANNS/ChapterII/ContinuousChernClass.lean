module

public import ANNS.ChapterII.ContinuousExponential
public import ANNS.ChapterII.CechFirstGlobal

/-! # ANNS II.3.86. Classification of transition classes and the integral logarithmic cocycle -/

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

variable [T2Space X] [ParacompactSpace X]

theorem exp_bijective (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] (n : ℕ) :
    Function.Bijective (connectingS (sequence_exact X) (n+1)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨y,rfl⟩ := connectingS_kernel (sequence_exact X) z hz
    rw [scalar_acyclic y,map_zero]
  · intro z
    exact Sheaf.H.longSequence_exact₁ (sequence_exact X) z (scalar_acyclic _) rfl

def deltaExp (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] (n : ℕ) :
    Hs (units X) (n+1) ≃+ Hs (GX X ℤ) (n+2) :=
  AddEquiv.ofBijective (connectingS (sequence_exact X) (n+1)) (exp_bijective X n)

def example_3_86 (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] :
    Global (units X) 1 ≃+ Hs (GX X ℤ) 2 :=
  (AddEquiv.ofBijective (globalMap (units X) 1).hom
    (global_bijective (units X) 1)).trans (deltaExp X 0)

def firstChern (hu : iSup U = ⊤) (g : A (units X) U 1)
    (hg : d (units X) U 1 g = 0) : Hs (GX X ℤ) 2 :=
  example_3_86 X (leg (units X).obj 1 hu (cl g hg))

theorem firstChern_log (hu : iSup U = ⊤) (g : A (units X) U 1)
    (hg : d (units X) U 1 g = 0) (f : A (scalars X) U 1)
    (hf : cm U (exponential X) 1 f = g) :
    ∃ (a : A (GX X ℤ) U 2) (ha : d (GX X ℤ) U 2 a = 0),
      cm U (incl X) 2 a = d (scalars X) U 1 f ∧
      kappa (GX X ℤ) 2 hu (cl a ha) = firstChern hu g hg := by
  have h := sequence_exact X
  obtain ⟨a,ha,he⟩ := shift_up h f (by
    change d (units X) U 1 (cm U (exponential X) 1 f) = 0
    rw [hf,hg])
  refine ⟨a,ha,he.symm,?_⟩
  change _ = deltaExp X 0 (globalMap (units X) 1 (leg (units X).obj 1 hu (cl g hg)))
  rw [global_apply]
  exact boundary_lift h hu g hg f hf a ha he.symm

theorem firstChern_refine {κ : Type} {V : κ → Opens X} (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (r : Refinement U V) (g : A (units X) U 1) (hg : d (units X) U 1 g = 0) :
    firstChern hv (pull (units X).obj r 1 g) (by rw [d_pull r g,hg,map_zero]) =
      firstChern hu g hg := by
  unfold firstChern
  rw [← cl_pull,leg_apply]

end ExponentialSequence

end ANNS.ChapterII
