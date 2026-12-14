module

public import ANNS.ChapterI.SmoothRestrictions

/-! # Actual compatible smooth-function families, toward ANNS I.8.14

The compatibility condition is equality of actual functions on overlaps. It is
closed in the countable product of the existing smooth-function Fréchet spaces.
Compatible families glue to a genuine smooth function, with the established
zero-extension convention; no gluing axiom is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def evaluation {U : Set E} (hU : IsOpen U) (K : CompactCover U) (x : E) (hx : x ∈ U) :
    Space hU K →L[ℂ] ℂ := by
  let r : Space hU K →ₗ[ℂ] ℂ :=
    {toFun := fun f ↦ f.val x,map_add' := fun _ _ ↦ rfl,map_smul' := fun _ _ ↦ rfl}
  refine ⟨r,?_⟩
  apply WithSeminorms.continuous_normedSpace_rng _ (withSeminorms hU K) r
  obtain ⟨j,hj⟩ := K.covers x hx
  refine ⟨{(j,0)},1,?_⟩
  intro f
  simp only [one_smul,Finset.sup_singleton,coe_normSeminorm,Seminorm.comp_apply]
  change ‖f.val x‖ ≤ seminorm hU K (j,0) f
  simpa only [norm_iteratedFDerivWithin_zero] using norm_jet_le_seminorm hU K j 0 f hj

variable (V : ℕ → Set E) (hV : ∀ j,IsOpen (V j)) (L : ∀ j,CompactCover (V j))

def compatible : Submodule ℂ (∀ j,Space (hV j) (L j)) where
  carrier := {f | ∀ j k (x : ↥(V j ∩ V k)),(f j).val x.val=(f k).val x.val}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := by
    intro f g hf hg j k x
    change (f j).val x.val+(g j).val x.val=(f k).val x.val+(g k).val x.val
    rw [hf j k x,hg j k x]
  smul_mem' := by
    intro c f hf j k x
    change c * (f j).val x.val=c * (f k).val x.val
    rw [hf j k x]

theorem compatible_closed : IsClosed (compatible V hV L : Set (∀ j,Space (hV j) (L j))) := by
  change IsClosed {f : ∀ j,Space (hV j) (L j) |
    ∀ j k (x : ↥(V j ∩ V k)),(f j).val x.val=(f k).val x.val}
  simp_rw [ofPred_forall]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_iInter fun x ↦ ?_
  exact isClosed_eq
    ((evaluation (hV j) (L j) x.val x.property.1).continuous.comp (continuous_apply j))
    ((evaluation (hV k) (L k) x.val x.property.2).continuous.comp (continuous_apply k))

/-- The actual overlap-compatible families form a complete space. -/
theorem compatible_complete (hL : ∀ j,(L j).CoversLocally) :
    CompleteSpace (compatible V hV L) := by
  let : ∀ j,CompleteSpace (Space (hV j) (L j)) := fun j ↦ completeSpace (hV j) (L j) (hL j)
  exact (compatible_closed V hV L).isComplete.completeSpace_coe

theorem compatible_firstCountable : FirstCountableTopology (compatible V hV L) :=
  Topology.IsInducing.firstCountableTopology (f := (compatible V hV L).subtype) .subtypeVal

variable {U : Set E} (hVU : ∀ j,V j ⊆ U) (hcover : ∀ x ∈ U,∃ j,x ∈ V j)

def glueFun (s : compatible V hV L) (x : E) : ℂ := by
  classical
  exact if hx : x ∈ U then (s.val (hcover x hx).choose).val x else 0

include hVU in
theorem glueFun_eqOn (s : compatible V hV L) (j : ℕ) :
    EqOn (glueFun V hV L hcover s) (s.val j).val (V j) := by
  intro x hx
  dsimp only [glueFun]
  rw [dite_eq_left (hVU j hx)]
  exact s.property _ j ⟨x,(hcover x (hVU j hx)).choose_spec,hx⟩

/-- Gluing compatible local smooth functions gives an actual smooth global function. -/
def glue (s : compatible V hV L) : Functions U :=
  ⟨glueFun V hV L hcover s,by
    intro x hx
    obtain ⟨j,hj⟩ := hcover x hx
    have he : glueFun V hV L hcover s =ᶠ[𝓝 x] (s.val j).val := by
      filter_upwards [(hV j).mem_nhds hj] with y hy
      exact glueFun_eqOn V hV L hVU hcover s j hy
    exact (((s.val j).property.1.contDiffAt ((hV j).mem_nhds hj)).congr_of_eventuallyEq he).contDiffWithinAt,
    by intro x hx; exact dite_eq_right hx⟩

theorem glue_eqOn (s : compatible V hV L) (j : ℕ) :
    EqOn (glue V hV L hVU hcover s).val (s.val j).val (V j) :=
  glueFun_eqOn V hV L hVU hcover s j

/-- A function vanishing outside U is uniquely determined by its restrictions. -/
theorem glue_unique (s : compatible V hV L) (f : Functions U)
    (hf : ∀ j,EqOn f.val (s.val j).val (V j)) : glue V hV L hVU hcover s=f := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · obtain ⟨j,hj⟩ := hcover x hx
    exact (glue_eqOn V hV L hVU hcover s j hj).trans (hf j hj).symm
  · rw [(glue V hV L hVU hcover s).property.2 x hx,f.property.2 x hx]

end ANNS.SmoothFunctions
