module

public import Oka.UniformOpen

/-! Finite extraction on a compact subset of the common domain of definition of an arbitrary family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank Stein.Open Locality
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

variable (s : T → Sec M U) (hM : Coherent R M)
include D a hM

theorem compact_family {K : Set X} (k : IsCompact K) (i : K ⊆ U) :
    ∃ (F : Finset T) (V : Opens X) (j : V ≤ U), K ⊆ V ∧
      ∀ x (hx : x ∈ V), familyAt c s (j hx) =
        familyAt c (fun l : F => s l.val) (j hx) := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hk : IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (fun y hy => ⟨⟨y,i hy⟩,rfl⟩)]
    exact k
  obtain ⟨F,W,hw,e⟩ := compact (openThick D U) (subScalars U c) (sub_atlas a U)
    (localSections U s) (Open.coherent U hM) hk
  refine ⟨F,up U W,up_le U,fun x hx => (up_mem U ⟨x,i hx⟩).mpr (hw hx),?_⟩
  intro x hx
  let z : U := ⟨x,up_le U hx⟩
  have he := e z ((up_mem U z).mp hx)
  apply SetLike.coe_injective
  exact (opens_span c U s z).symm.trans
    ((congrArg (fun P : JetInterpolation.Part (subScalars U c) (Open.restrict U M) z =>
      StalkModule.fromOpen c M U z '' (P : Set _)) he).trans
      (opens_span c U (fun l : F => s l.val) z))

theorem finite_near (hp : p ∈ U) :
    ∃ (F : Finset T) (V : Opens X) (i : V ≤ U), p ∈ V ∧
      ∀ x (hx : x ∈ V), familyAt c s (i hx) =
        familyAt c (fun l : F => s l.val) (i hx) := by
  obtain ⟨F,V,i,hv,e⟩ := compact_family D c a s hM isCompact_singleton (singleton_subset_iff.mpr hp)
  exact ⟨F,V,i,hv (mem_singleton p),e⟩
end Oka.Grauert.Uniformity
