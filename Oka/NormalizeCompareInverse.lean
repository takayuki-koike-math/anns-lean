module

public import Oka.NormalizeCompareHomeomorph

/-! The inverse comparison is holomorphic: isolate the chosen germ, descend it, and recover it on every nearby fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j} (h : IsNormalization u)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

variable [T2Space Y]

namespace IsNormalization

theorem compare_local (k : Hol B q r) :
    ∃ f, Weak A (j q) f ∧ r =ᶠ[𝓝 q] fun y => (h.compare y).val f := by
  obtain ⟨s,t,g,_⟩ := h.isolate k
  refine ⟨s ∘ h.choose,h.weak g,t.trans ?_⟩
  filter_upwards [(j.hom.continuous.tendsto q).eventually
    (h.near fun y hy => (g y hy).near)] with y hy
  exact (h.compare_val hy).symm

theorem inverse_hol (k : Hol B (h.homeo.symm w) r) :
    Hol (functions A) w (r ∘ h.homeo.symm) := by
  obtain ⟨f,hf,e⟩ := h.compare_local k
  have t (z : Branch A) : h.compare (h.homeo.symm z) = z := h.homeo.apply_symm_apply z
  have i : j (h.homeo.symm w) = w.base :=
    (h.compare_base _).symm.trans (congrArg Branch.base (t _))
  rw [i] at hf
  refine hol_iff.mpr ⟨f,hf,?_⟩
  filter_upwards [(h.homeo.symm.continuous.tendsto w).eventually e] with z hz
  exact hz.trans (congrArg (fun y => y.val f) (t z))

def inverse : Grauert.Map (functions A) B (SteinFactor.hom h.homeo.symm) :=
  ofHol fun _ _ => h.inverse_hol

theorem identification : Chart B (functions A) h.homeo :=
  SteinFactor.biholomorphic (e := h.homeo) h.compareMap h.inverse

end IsNormalization
end Oka.Grauert.Normalize
