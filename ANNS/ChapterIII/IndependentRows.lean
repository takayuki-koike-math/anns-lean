module

public import ANNS.ChapterIII.SubmersionCompletion
public import ANNS.ChapterIII.DomainFunctions
public import ANNS.ChapterIII.HolomorphicDimension

/-! # ANNS III.2.52. Surjective linear combinations of the given equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

open Module

theorem independent (L : H n →L[ℂ] H m) :
    ∃ B : H m →L[ℂ] H (finrank ℂ (LinearMap.range L.toLinearMap)),
      Function.Surjective (B.comp L) := by
  let K := LinearMap.range L.toLinearMap
  let d := finrank ℂ K
  let e : K ≃L[ℂ] H d := ContinuousLinearEquiv.ofFinrankEq (by simp [H,d])
  obtain ⟨q,hq⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let B := e.toContinuousLinearMap.comp q.toContinuousLinearMap
  have he (z : K) : B z.val = e z := congrArg e (DFunLike.congr_fun hq z)
  refine ⟨B,fun v ↦ ?_⟩
  obtain ⟨x,hx⟩ := (e.symm v).property
  refine ⟨x,?_⟩
  change B (L.toLinearMap x) = v
  rw [hx,he,e.apply_symm_apply]

theorem expand (L : H m →L[ℂ] ℂ) (x : H m) :
    L x = ∑ j, L ((Pi.basisFun ℂ (Fin m)) j) * x j := by
  let b := Pi.basisFun ℂ (Fin m)
  have he := congrArg L (b.sum_repr x)
  rw [map_sum] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul]
  change (Pi.basisFun ℂ (Fin m)).repr x i * L (b i) = L (b i) * x i
  rw [Pi.basisFun_repr,mul_comm]

theorem linear_equation (I : Ideal (Oka.HolGerm (H n))) (z : H n)
    (g : H n → H m) (hg : AnalyticAt ℂ g z)
    (ht : ∀ i (h : AnalyticAt ℂ (fun w ↦ g w i) z),
      Oka.germAt (fun w ↦ g w i) z h ∈ I) (L : H m →L[ℂ] ℂ) :
    Oka.germAt (L ∘ g) z ((L.analyticAt _).comp hg) ∈ I := by
  let c := fun j ↦ L ((Pi.basisFun ℂ (Fin m)) j)
  let f (j : Fin m) (w : H n) := c j * g w j
  have hi (j) := (analyticAt_pi_iff (f := fun i w ↦ g w i)).mp hg j
  have hf (j) : AnalyticAt ℂ (f j) z := analyticAt_const.mul (hi j)
  have he : (L ∘ g) =ᶠ[𝓝 z] (fun w ↦ ∑ i, f i w) :=
    Eventually.of_forall fun w ↦ expand L (g w)
  have hs := ((L.analyticAt _).comp hg).congr he
  rw [Oka.germAt_congr _ hs he,Oka.germAt_sum f z hf hs]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  exact Ideal.mul_mem_left I (Oka.germAt (fun _ ↦ c j) z analyticAt_const) (ht j (hi j))

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
