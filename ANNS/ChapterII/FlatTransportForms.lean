module

public import ANNS.ChapterII.FlatTransportIdentity
public import ANNS.ChapterI.FlatMapLeftInverse

/-! # ANNS II.3.65, II.3.73, II.3.83. A change of flat atlas on all opens, including a change of the auxiliary charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))

variable {U V : Opens M} {q : ℕ}

def linear (U : Opens M) (q : ℕ) : Open.Space A U q →ₗ[ℂ] Open.Space D U q :=
  P.pull hc hd A D contMDiff_id (fun _ hx ↦ hx) q

theorem linear_eval (a : Open.Space A U q) (x : M)
    (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    (linear P hc hd A D U q a).val x v =
      P.val x • (show Fin r → ℂ from a.val x v) := by
  by_cases hx : x ∈ U
  · change (P.pull hc hd A D contMDiff_id (U := U) (V := U) _ q a).val x v = _
    rw [P.pull_eval hc hd A D contMDiff_id _ a hx,mfderiv_id]
    rfl
  · rw [(linear P hc hd A D U q a).property.2 x hx,a.property.2 x hx]
    exact (smul_zero (P.val x) : P.val x • (0 : Fin r → ℂ) = 0).symm

theorem linear_restrict (i : V ≤ U) (a : Open.Space A U q) :
    linear P hc hd A D V q (Open.restriction A V U i a) =
      Open.restriction D V U i (linear P hc hd A D U q a) :=
  (P.pull_restrict hc hd A D contMDiff_id (fun _ hx ↦ hx) (fun _ hx ↦ hx) i i a).symm

theorem linear_d (a : Open.Space A U q) :
    linear P hc hd A D U (q+1) (NativeOpenFlat.d c hc A U q a) =
      NativeOpenFlat.d d hd D U q (linear P hc hd A D U q a) :=
  P.pull_d hc hd A D contMDiff_id (fun _ hx ↦ hx) q a

theorem linear_left (a : Open.Space A U q) :
    linear (backward P) hd hc D A U q (linear P hc hd A D U q a) = a :=
  P.pull_left hc hd A D contMDiff_id contMDiff_id (s := id) (fun _ ↦ rfl)
    (fun _ hx ↦ hx) (fun _ hx ↦ hx) a

def openEquiv (U : Opens M) (q : ℕ) : Open.Space A U q ≃ₗ[ℂ] Open.Space D U q :=
  { linear P hc hd A D U q with
    invFun := linear (backward P) hd hc D A U q
    left_inv := linear_left P hc hd A D
    right_inv := by
      intro a
      have h := linear_left (backward P) hd hc D A a
      rw [backward_twice] at h
      exact h }

def morphism : (forms c hc A).Morphism (forms d hd D) where
  f q := { component := fun U ↦ linear P hc hd A D U q
           natural := fun _ _ i a ↦ linear_restrict P hc hd A D i a }
  comm _ _ a := (linear_d P hc hd A D a).symm

end ANNS.ChapterII.LocalDeRham.Change
