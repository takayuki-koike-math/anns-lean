module

public import Oka.GenerationPush
public import Oka.InfiniteSupportLocus
public import Oka.LerayModification

/-! A uniform finite tuple generates off the analytic exceptional locus over any compact subset of the Stein base. The morphism only needs to be proper on the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

def outside (a : Atlas A) (b : Atlas B) (g : Map A B f) (T : Thickening R A)
    (hf : ProperSupport f M) (hM : Coherent R M) : Opens X :=
  ⟨(exceptional f (moduleSupport M))ᶜ,
    (analytic_exceptional a b g (support_analytic_thickening T a hM) hf).closed.isOpen_compl⟩

include a b u H hf hM

theorem over_compact (hE : IsCompact E) :
    ∃ (J : Type) (_ : Fintype J) (s : J → Sec M ⊤) (V : Opens Y), E ⊆ V ∧
      Generates M (fun i => rst M (le_top (a := pre f V ⊓ outside a b g T hf hM)) (s i)) := by
  have ht := coherent_via_iso (zeroth u.σ M).symm (grauert_on_support u a b hf hM 0)
  obtain ⟨J,fj,s,V,hv,hg⟩ := D.compact_theoremA H ht hE
  refine ⟨J,fj,fun i => upstairs u.σ M ⊤ (s i),V,hv,spans_on.mpr ?_⟩
  intro x hx
  exact of_push u.σ hf hx.2 s (spans_on.mp hg _ hx.1)

theorem on_compact (hk : IsCompact K) (h : Disjoint K (exceptional f (moduleSupport M))) :
    ∃ (J : Type) (_ : Fintype J) (s : J → Sec M ⊤) (U : Opens X), K ⊆ U ∧
      Generates M (fun i => rst M (le_top (a := U)) (s i)) := by
  obtain ⟨J,fj,s,V,hv,hg⟩ := over_compact u a b H hf hM (hk.image f.hom.continuous)
  exact ⟨J,fj,s,pre f V ⊓ outside a b g T hf hM,fun x hx => ⟨hv (mem_image_of_mem f hx),disjoint_left.mp h hx⟩,hg⟩

theorem off_exceptional (h : x ∉ exceptional f (moduleSupport M)) : Generated M x := by
  obtain ⟨J,fj,s,U,hu,hg⟩ := on_compact u a b H hf hM isCompact_singleton
    (disjoint_singleton_left.mpr h)
  exact generated_of_spans (spans_on.mp hg x (hu rfl))
end Oka.Grauert.Generation
