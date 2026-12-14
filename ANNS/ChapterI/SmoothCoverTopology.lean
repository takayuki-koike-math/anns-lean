module

public import ANNS.ChapterI.SmoothGluing
public import ANNS.ChapterI.FrechetOpenMapping

/-! # The topology of actual compatible smooth-function families, toward I.8.14

Restriction to an arbitrary countable open cover is a continuous linear bijection
onto the actual overlap-compatible families. Completeness and the proved Fréchet
open mapping theorem make it a continuous linear equivalence.
This is the scalar Euclidean case; general bundle chart transitions remain separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} (hU : IsOpen U) (K : CompactCover U)
    (hK : K.CoversLocally) (hmK : Monotone K.sets)
variable (V : ℕ → Set E) (hV : ∀ j,IsOpen (V j)) (L : ∀ j,CompactCover (V j))
    (hVU : ∀ j,V j ⊆ U)

def restrictFamily : Space hU K →L[ℂ] compatible V hV L :=
  (ContinuousLinearMap.pi (fun j ↦ restriction (hV j) (hVU j) hU K (L j) hK hmK)).codRestrict
    (compatible V hV L) (by
      intro f j k x
      change (restrictionLM (hVU j) f).val x.val=(restrictionLM (hVU k) f).val x.val
      rw [restrictionLM_eqOn (hVU j) f x.property.1,
        restrictionLM_eqOn (hVU k) f x.property.2])

variable (hcover : ∀ x ∈ U,∃ j,x ∈ V j)

include hcover in
theorem restrictFamily_bijective : Bijective (restrictFamily hU K hK hmK V hV L hVU) := by
  constructor
  · intro f g he
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · obtain ⟨j,hj⟩ := hcover x hx
      have hjEq := congrArg (fun s : compatible V hV L ↦ (s.val j).val x) he
      change (restrictionLM (hVU j) f).val x=(restrictionLM (hVU j) g).val x at hjEq
      rwa [restrictionLM_eqOn (hVU j) f hj,restrictionLM_eqOn (hVU j) g hj] at hjEq
    · rw [f.property.2 x hx,g.property.2 x hx]
  · intro s
    refine ⟨glue V hV L hVU hcover s,?_⟩
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ V j
    · change (restrictionLM (hVU j) (glue V hV L hVU hcover s)).val x=(s.val j).val x
      rw [restrictionLM_eqOn (hVU j) _ hx]
      exact glue_eqOn V hV L hVU hcover s j hx
    · change (restrictionLM (hVU j) (glue V hV L hVU hcover s)).val x=(s.val j).val x
      rw [(restrictionLM (hVU j) (glue V hV L hVU hcover s)).property.2 x hx,
        (s.val j).property.2 x hx]

/-- The countable-cover topology is the intrinsic C∞ topology in the scalar Euclidean case. -/
def coverEquiv (hL : ∀ j,(L j).CoversLocally) : Space hU K ≃L[ℂ] compatible V hV L := by
  let : CompleteSpace (Space hU K) := completeSpace hU K hK
  let : CompleteSpace (compatible V hV L) := compatible_complete V hV L hL
  let : FirstCountableTopology (compatible V hV L) := compatible_firstCountable V hV L
  let : IsUniformAddGroup (compatible V hV L) := (compatible V hV L).toAddSubgroup.isUniformAddGroup
  let : ContinuousSMul ℝ (Space hU K) := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ (compatible V hV L) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (Space hU K) := (withSeminorms hU K).toLocallyConvexSpace
  let R := restrictFamily hU K hK hmK V hV L hVU
  have hR := restrictFamily_bijective hU K hK hmK V hV L hVU hcover
  let e := LinearEquiv.ofBijective R.toLinearMap hR
  have ho : IsOpenMap R := FrechetOpen.isOpenMap_frechet (R.restrictScalars ℝ) hR.2
  exact {
    toLinearEquiv := e
    continuous_toFun := R.continuous
    continuous_invFun := e.toEquiv.continuous_symm_iff.mpr ho
  }

end ANNS.SmoothFunctions
