module

public import ANNS.ChapterIII.NemirovskiMass
public import ANNS.ChapterIII.HermitianVolumeRegularity

/-! # ANNS III.2.191. Vanishing of the integral of the squared complex Hessian of every cutoff profile. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2620000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5300
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold Bundle
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection OneOne Levi
open scoped ComplexOrder ComplexConjugate TensorProduct
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {r n : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
variable (P : Presentation A V r) {b : A.Pure 2} (g : Fundamental.Metric b)
variable {ψ : X → ℝ} {c : OpenPartialHomeomorph X (H n)} {z : H n}
variable {K : Set X} {a : ℝ}
open Hodge MeasureTheory HodgeVolume
variable (h : SmoothReal A ψ)
variable {e : OpenPartialHomeomorph X (H 2)} {w : H 2}
variable (he : A.Admits ⟨2,e⟩) (hw : w ∈ e.target)
open Plurisubharmonic.Strict

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem stokes_mass (p : Carried (fluxForm P h) K) (k : IsCompact K) :
    (∫ x, mass P g h x ∂dV g) = 0 := by
  have i := Carried.integrable g (p.part .hol k.isClosed) k
  have e := stokes_part g .hol (fluxForm P h) p k
  unfold Hodge.integral at e
  unfold mass
  exact (integral_re i).trans (congrArg Complex.re e)

theorem stokes_profile (k : IsCompact (slab ψ a)) (n : ℕ) :
    (∫ x, expression (weight a n) ψ (mass P g h) (traceMass P g h) x ∂dV g) = 0 := by
  rw [← mass_profile P g h]
  exact stokes_mass P g _ (profile_carried P h a n) k

end ANNS.ChapterIII.Nemirovski


