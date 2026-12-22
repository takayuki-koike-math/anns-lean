module

public import ANNS.ChapterIII.FiberPowerDescent

/-! # ANNS III.2.205. Pullback by the power map has closed range for the compact-open topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}
open Kazama Kazama.Suspension
variable {A D : Opens ℂ} {s : ℝ} {b : Bool}
variable {m : ℕ}

def powerMap (A : Opens ℂ) (hm : 0 < m) : C(↥A,↥(powerImage A hm)) :=
  ⟨fun w => ⟨w.val^m,power_mem hm w.property⟩,(continuous_subtypeVal.pow _).subtype_mk _⟩

theorem powerMap_surjective (A : Opens ℂ) (hm : 0 < m) : Surjective (powerMap A hm) := by
  rintro ⟨_,w,hw,rfl⟩
  exact ⟨⟨w,hw⟩,rfl⟩

def pull (A : Opens ℂ) (hm : 0 < m) (f : Space (powerImage A hm)) : Space A :=
  element (f := fun z => Kazama.extend (values _ f) (z^m))
    (fun _ hz => (analytic f _ (power_mem hm hz)).comp
      (f := fun w : ℂ => w^m) (analyticAt_id.pow m))

theorem pull_eval (A : Opens ℂ) (hm : 0 < m) (f : Space (powerImage A hm)) (z : A) :
    values A (pull A hm f) z = values _ f (powerMap A hm z) :=
  extend_eq _ (power_mem hm z.property)

def powerPull (A : Opens ℂ) (hm : 0 < m) : Space (powerImage A hm) →L[ℂ] Space A where
  toFun := pull A hm
  map_add' f g := by
    apply values_ext
    intro z
    simp only [pull_eval,map_add,ContinuousMap.add_apply]
  map_smul' c f := by
    apply values_ext
    intro z
    simp only [pull_eval,map_smul,ContinuousMap.smul_apply,RingHom.id_apply]
  cont := by
    change Continuous (fun f : Space _ => (show Hol A from pull A hm f))
    apply continuous_induced_rng.mpr
    exact ((ContinuousMap.compCLM ℂ ℂ (powerMap A hm)).comp (values _)).continuous.congr
      fun f => ContinuousMap.ext fun z => (pull_eval A hm f z).symm

theorem powerPull_eval (A : Opens ℂ) (hm : 0 < m) (f : Space (powerImage A hm)) (z : A) :
    values A (powerPull A hm f) z = values _ f (powerMap A hm z) := pull_eval A hm f z

theorem powerPull_injective (A : Opens ℂ) (hm : 0 < m) : Injective (powerPull A hm) := by
  intro f g e
  apply values_ext
  intro z
  obtain ⟨w,rfl⟩ := powerMap_surjective A hm z
  rw [← powerPull_eval,← powerPull_eval,e]

theorem powerPull_range (A : Opens ℂ) (hm : 0 < m) (f : Space A) :
    f ∈ (powerPull A hm).range ↔
      ∀ x y : A, powerMap A hm x = powerMap A hm y → values A f x = values A f y := by
  constructor
  · rintro ⟨g,rfl⟩ x y he
    change values A (powerPull A hm g) x = values A (powerPull A hm g) y
    rw [powerPull_eval,powerPull_eval,he]
  intro h
  obtain ⟨g,hg,e⟩ := descend hm (analytic f) (by
    intro w hw z hz he
    rw [extend_eq _ hw,extend_eq _ hz]
    exact h ⟨w,hw⟩ ⟨z,hz⟩ (Subtype.ext he))
  refine ⟨element hg,values_ext fun w => ?_⟩
  change values A (powerPull A hm (element hg)) w = _
  rw [powerPull_eval,element_eval]
  exact (e w.val w.property).trans (extend_eq _ w.property)

theorem powerPull_closed (A : Opens ℂ) (hm : 0 < m) :
    IsClosed ((powerPull A hm).range : Set (Space A)) := by
  have e : ((powerPull A hm).range : Set (Space A)) =
      {f | ∀ x y : A, powerMap A hm x = powerMap A hm y → values A f x = values A f y} :=
    Set.ext (powerPull_range A hm)
  rw [e]
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (Kazama.eval x).continuous (Kazama.eval y).continuous

end ANNS.ChapterIII.FiberExpansion.Laurent

