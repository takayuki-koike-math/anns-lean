module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Complex.Basic

/-! # All smooth fields with the compact-open topology of their actual derivatives

No boundedness or compact-support condition is imposed. The topology is induced
by the value and all actual iterated Frechet derivatives, each in its ordinary
compact-open continuous-map space. This is the usual C-infinity topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ContDiff

namespace ANNS.SmoothFields

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

def smoothSubmodule : Submodule ℂ C(E,G) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E ↦ (0 : G))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (fun x ↦ f x+g x)
    exact hf.add hg
  smul_mem' c f hf := by
    change ContDiff ℝ ∞ (fun x ↦ c • f x)
    exact contDiff_const.smul hf

def Space : Type _ := smoothSubmodule E G

instance : AddCommGroup (Space E G) := inferInstanceAs (AddCommGroup (smoothSubmodule E G))
instance : Module ℂ (Space E G) := inferInstanceAs (Module ℂ (smoothSubmodule E G))

def valueLM : Space E G →ₗ[ℂ] C(E,G) := (smoothSubmodule E G).subtype

theorem smooth (f : Space E G) : ContDiff ℝ ∞ f.val := f.property

def jetLM (m : ℕ) : Space E G →ₗ[ℂ] C(E,E [×m]→L[ℝ] G) where
  toFun f := ⟨iteratedFDeriv ℝ m f.val,(smooth E G f).continuous_iteratedFDeriv (by simp)⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDeriv_add_apply ((smooth E G f).of_le (by simp)).contDiffAt
      ((smooth E G g).of_le (by simp)).contDiffAt
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDeriv_const_smul_apply ((smooth E G f).of_le (by simp)).contDiffAt

def allJetsLM : Space E G →ₗ[ℂ] C(E,G) × ∀ m : ℕ,C(E,E [×m]→L[ℝ] G) :=
  (valueLM E G).prod (LinearMap.pi (jetLM E G))

instance : TopologicalSpace (Space E G) := TopologicalSpace.induced (allJetsLM E G) inferInstance

instance : IsTopologicalAddGroup (Space E G) :=
  Topology.IsInducing.isTopologicalAddGroup (allJetsLM E G) ⟨rfl⟩

instance : ContinuousSMul ℂ (Space E G) := continuousSMul_induced (allJetsLM E G)

theorem allJets_injective : Function.Injective (allJetsLM E G) := by
  intro f g h
  apply Subtype.ext
  exact congrArg Prod.fst h

instance : T2Space (Space E G) :=
  (show Topology.IsEmbedding (allJetsLM E G) from ⟨⟨rfl⟩,allJets_injective E G⟩).t2Space

/-- Forgetting derivatives is continuous for the actual C-infinity topology. -/
def valueCLM : Space E G →L[ℂ] C(E,G) := ⟨valueLM E G,by
  have h : Continuous (allJetsLM E G) := continuous_induced_dom
  exact continuous_fst.comp h⟩

def jetCLM (m : ℕ) : Space E G →L[ℂ] C(E,E [×m]→L[ℝ] G) := ⟨jetLM E G m,by
  have h : Continuous (allJetsLM E G) := continuous_induced_dom
  exact (continuous_apply m).comp (continuous_snd.comp h)⟩

def ofContDiff (f : E → G) (hf : ContDiff ℝ ∞ f) : Space E G :=
  ⟨⟨f,hf.continuous⟩,hf⟩

theorem value_ofContDiff (f : E → G) (hf : ContDiff ℝ ∞ f) (x : E) :
    valueCLM E G (ofContDiff E G f hf) x=f x := rfl

theorem jet_ofContDiff (f : E → G) (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : E) :
    jetCLM E G m (ofContDiff E G f hf) x=iteratedFDeriv ℝ m f x := rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Space E G) :
    Continuous f ↔ Continuous (fun x ↦ valueCLM E G (f x)) ∧
      ∀ m,Continuous (fun x ↦ jetCLM E G m (f x)) := by
  rw [continuous_induced_rng]
  exact continuous_prodMk.trans (and_congr_right (fun _ ↦ continuous_pi_iff))

end ANNS.SmoothFields
