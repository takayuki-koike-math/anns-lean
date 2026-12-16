module

public import Oka.SteinDomains
public import Oka.EmbeddingConsequences

/-! The classical Stein manifold conditions, phrased using ordinary complex-smooth maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace V X]
variable {D : Opens X} {d : ℕ} {I : Type} [Fintype I]


/-- In each local coordinate chart the forward map is defined and holomorphic
on all of D. Only the inverse is required on the target of the chart. -/
structure SteinManifold (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] (D : Opens X) (d : ℕ) : Prop where
  convex : HolomorphicallyConvex V D
  separate : ∀ x y : D, x ≠ y → ∃ f : X → ℂ,
    ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ) ∞ f D ∧ f x ≠ f y
  charts : ∀ x : D, ∃ e : OpenPartialHomeomorph X (Fin d → ℂ), x.val ∈ e.source ∧
    ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,Fin d → ℂ) ∞ e D ∧
    ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,V) ∞ e.symm e.target

theorem holomorphic_tuple (s : I → (manifold V D).Global) :
    ∃ f : X → (I → ℂ), ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,I → ℂ) ∞ f D ∧
      ∀ x : D, f x = (manifold V D).tuple s x := by
  refine ⟨fun x i => functionOfSection D ⊤ (E := V) (s i) x,
    contMDiffOn_pi_module_iff.mpr ?_,fun x => funext (fun i =>
      functionOfSection_value D ⊤ (s i) ⟨x,trivial⟩)⟩
  intro i
  have h := functionOfSection_holomorphic D ⊤ (E := V) (s i)
  rwa [ambientOpen_top] at h

theorem manifold_calculus : (manifold V D).Calculus := by
  intro I fi s U g hg
  obtain ⟨f,hf,he⟩ := holomorphic_tuple s
  have h : ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ) ∞ (g ∘ f) (ambientOpen D U) := by
    rintro _ ⟨x,hx,rfl⟩
    have ht : AnalyticAt ℂ g (f x) := by rw [he]; exact hg x hx
    exact (((contMDiffAt_iff_contDiffAt (n := ∞)).mpr ht.contDiffAt).comp _
      (hf.contMDiffAt (D.isOpen.mem_nhds x.property))).contMDiffWithinAt
  exact ⟨sectionOfFunction D U _ h,fun x => congrArg g (he x.val)⟩

namespace SteinManifold
variable (H : SteinManifold V D d)
include H

theorem bound : LocalDimensionLE (manifold V D) d := by
  intro p
  obtain ⟨e,hp,he,hi⟩ := H.charts p
  let s : Fin d → (manifold V D).Global := fun i =>
    sectionOfFunction D ⊤ (fun x => e x i) (by
      rw [ambientOpen_top]; exact contMDiffOn_pi_module_iff.mp he i)
  let U : Opens D := ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtypeVal⟩
  have eq : (manifold V D).tuple s = e ∘ Subtype.val := rfl
  refine ⟨_,inferInstance,s,U,hp,?_,by simp⟩
  constructor
  · intro x hx y hy h
    exact Subtype.ext (e.injOn hx hy h)
  · intro x hx P hP
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at hP
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x.val) := by
      simpa only [e.left_inv (show x.val ∈ e.source from hx)] using
        (e.continuousAt_symm (e.map_source hx)).tendsto
    refine (ht.eventually hP).mono ?_
    intro z hz y hy h
    exact hz y ((e.left_inv hy).symm.trans (congrArg e.symm h))
  · intro W k x hx
    have hsub : (ambientOpen D W : Set X) ⊆ e.source := by
      rintro _ ⟨y,hy,rfl⟩; exact k hy
    have ho : IsOpen ((manifold V D).tuple s '' (W : Set D)) := by
      rw [eq,image_comp]
      exact e.isOpen_image_of_subset_source (ambientOpen D W).isOpen hsub
    refine ⟨0,fun _ _ => 0,fun _ => analyticAt_const,?_⟩
    filter_upwards [ho.mem_nhds (mem_image_of_mem _ hx)] with z hz
    exact ⟨fun _ _ => rfl,fun _ => hz⟩
  · intro x hx W hxW a
    let f := functionOfSection D W (E := V) a
    have hf := functionOfSection_holomorphic D W (E := V) a
    have ho := e.symm.isOpen_inter_preimage (ambientOpen D W).isOpen
    have hmem : e x ∈ e.symm.source ∩ e.symm ⁻¹' (ambientOpen D W : Set X) :=
      ⟨e.map_source hx,⟨x,hxW,(e.left_inv hx).symm⟩⟩
    have han := (holomorphic_iff_analytic ho).mp
      (hf.comp (hi.mono (inter_subset_left)) inter_subset_right) (e x) hmem
    refine ⟨f ∘ e.symm,han,?_⟩
    filter_upwards [U.isOpen.mem_nhds hx] with y hy hyW
    change _ = f (e.symm (e y))
    rw [e.left_inv (show y.val ∈ e.source from hy)]
    exact (functionOfSection_value D W a ⟨y,hyW⟩).symm

theorem stein : IsStein (manifold V D) := by
  refine ⟨fun K hk => by rw [hull_eq]; exact H.convex K hk,?_,?_,manifold_calculus⟩
  · intro x y hxy
    obtain ⟨f,hf,he⟩ := H.separate x y hxy
    exact ⟨sectionOfFunction D ⊤ f (by rw [ambientOpen_top]; exact hf),he⟩
  · intro x
    obtain ⟨I,fi,s,U,hx,hc,_⟩ := H.bound x
    exact ⟨I,fi,s,U,hx,hc⟩

variable [T2Space D] [LocallyCompactSpace D] [SigmaCompactSpace D]

theorem embedding :
    ∃ f : X → (Fin (6*d+3) → ℂ),
      ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,Fin (6*d+3) → ℂ) ∞ f D ∧
      Topology.IsClosedEmbedding (fun x : D => f x) ∧
      (∀ z, Second.AnalyticSetAt (f '' (D : Set X)) z) ∧
      ∀ g : X → ℂ, ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ) ∞ g D →
        ∃ u : (Fin (6*d+3) → ℂ) → ℂ, AnalyticOnNhd ℂ u univ ∧ EqOn (u ∘ f) g D := by
  obtain ⟨s,hc,_,ha,hl⟩ := H.stein.embedding_entire H.bound
  obtain ⟨f,hf,he⟩ := holomorphic_tuple s
  have eq : (fun x : D => f x) = (manifold V D).tuple s := funext he
  refine ⟨f,hf,by rwa [eq],?_,?_⟩
  · rw [← eq] at ha
    have heq : range (fun x : D => f x) = f '' (D : Set X) := by
      ext z
      exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩,
        by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩
    rwa [heq] at ha
  · intro g hg
    obtain ⟨u,hu,he'⟩ := hl (sectionOfFunction D ⊤ g (by rw [ambientOpen_top]; exact hg))
    exact ⟨u,hu,fun x hx => (congrArg u (he ⟨x,hx⟩)).trans (he' ⟨x,hx⟩)⟩

theorem cartan {M : SheafOfModules.{0} (structureSheaf (E := V) D)}
    (hm : Coherent (structureSheaf (E := V) D) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  H.stein.cartan_via_embedding H.bound (M := M) hm

end SteinManifold

end Oka.Stein
