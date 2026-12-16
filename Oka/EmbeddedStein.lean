module

public import Oka.SteinSpace

/-! Criteria for embedded analytic spaces in a finite-dimensional vector space.
The ambient image only has to be analytic at its own points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}


theorem Functions.glue (A : Functions X) {f : X → ℂ}
    (h : ∀ x ∈ U, ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧
      ∃ b : Coeff A.R W, ∀ y : W, A.ev y b = f y) :
    ∃ a : Coeff A.R U, ∀ y : U, A.ev y a = f y := by
  choose W k hW b hb using fun x : U => h x.val x.property
  have hc : U ≤ iSup W := fun x hx => le_iSup W ⟨x,hx⟩ (hW ⟨x,hx⟩)
  have he (x y : U) :
      ρ A.R (inf_le_left (a := W x) (b := W y)) (b x) = ρ A.R inf_le_right (b y) := by
    apply A.ext
    intro z
    rw [A.res,A.res,hb,hb]
  obtain ⟨a,ha⟩ := (A.R.existsUnique_gluing' W U (fun i => homOfLE (k i)) hc b he).exists
  refine ⟨a,fun x => ?_⟩
  have hx : ρ A.R (k x) a = b x := ha x
  exact (A.res (k x) ⟨x.val,hW x⟩ a).symm.trans
    ((congrArg (A.ev ⟨x.val,hW x⟩) hx).trans (hb x _))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure Presentation (A : Functions X) (f : X → V) : Prop where
  embedding : Topology.IsEmbedding f
  analytic : ∀ p, Second.AnalyticSetAt (range f) (f p)
  pull : ∀ (U : Opens X) (g : V → ℂ), (∀ x ∈ U, AnalyticAt ℂ g (f x)) →
    ∃ a : Coeff A.R U, ∀ x : U, A.ev x a = g (f x)
  localRep : ∀ p (U : Opens X), p ∈ U → ∀ a : Coeff A.R U, ∃ g : V → ℂ,
    AnalyticAt ℂ g (f p) ∧ ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, A.ev ⟨y,hy⟩ a = g (f y)

namespace Presentation
variable {f : X → V} (h : Presentation A f)
include h

theorem calculus : A.Calculus := by
  intro I fi s W g hg
  apply A.glue (f := fun x => g (A.tuple s x))
  intro p hp
  choose u hu he using fun i => h.localRep p ⊤ trivial (s i)
  let F := fun z i => u i z
  have hF : AnalyticAt ℂ F (f p) := AnalyticAt.pi hu
  have ht : ∀ᶠ y in 𝓝 p, F (f y) = A.tuple s y :=
    (eventually_all.mpr he).mono (fun y hy => funext (fun i => (hy i trivial).symm))
  have hh := (hg p hp).comp_of_eq hF ht.self_of_nhds
  have hw : ∀ᶠ x in 𝓝 p, x ∈ W := W.isOpen.mem_nhds hp
  obtain ⟨B,hB,ho,hpB⟩ := mem_nhds_iff.mp (hw.and
    (ht.and ((h.embedding.continuous.tendsto p).eventually hh.eventually_analyticAt)))
  let T : Opens X := ⟨B,ho⟩
  obtain ⟨a,ha⟩ := h.pull T (g ∘ F) (fun _ hx => (hB hx).2.2)
  exact ⟨T,fun _ hx => (hB hx).1,hpB,a,fun y =>
    (ha y).trans (congrArg g (hB y.property).2.1)⟩

variable [Fintype I]

theorem coordinate_map (e : V ≃L[ℂ] (I → ℂ)) :
    ∃ s : I → A.Global, A.tuple s = e ∘ f := by
  choose s hs using fun i => h.pull ⊤ (fun x => e x i)
    (fun x _ => ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (e.analyticAt (f x)))
  exact ⟨s,funext (fun x => funext (fun i => hs i ⟨x,trivial⟩))⟩

theorem image (e : V ≃L[ℂ] (I → ℂ)) (W : Opens X) (x : X) (hx : x ∈ W) :
    Second.AnalyticSetAt ((e ∘ f) '' (W : Set X)) (e (f x)) := by
  obtain ⟨n,g,hg,he⟩ := h.analytic x
  have hw : ∀ᶠ z in 𝓝 (f x), ∀ y, f y = z → y ∈ W := by
    rw [← eventually_comap,← h.embedding.toIsInducing.nhds_eq_comap]
    exact W.isOpen.mem_nhds hx
  refine ⟨n,fun j => g j ∘ e.symm,
    fun j => (hg j).comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
  have hm : Tendsto e.symm (𝓝 (e (f x))) (𝓝 (f x)) := by
    simpa using e.symm.continuous.tendsto (e (f x))
  filter_upwards [hm.eventually (he.and hw)] with z hz
  rw [← show e.symm z ∈ range f ↔ ∀ i, (g i ∘ e.symm) z = 0 from hz.1]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ⟨y,(e.symm_apply_apply _).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,hz.2 y hy,(congrArg e hy).trans (e.apply_symm_apply _)⟩

theorem stein [FiniteDimensional ℂ V] (hc : ∀ K, IsCompact K → IsCompact (A.hull K)) :
    IsStein A := by
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  obtain ⟨s,hs⟩ := h.coordinate_map e
  have he : Topology.IsEmbedding (A.tuple s) := by
    rw [hs]
    exact e.toHomeomorph.isEmbedding.comp h.embedding
  refine ⟨hc,?_,fun x => ⟨_,inferInstance,s,⊤,trivial,?_⟩,h.calculus⟩
  · intro x y hxy
    by_contra! a
    exact hxy (he.injective (funext (fun i => a (s i))))
  constructor
  · exact he.injective.injOn
  · intro x _ P hp
    rw [he.toIsInducing.nhds_eq_comap,eventually_comap] at hp
    exact hp.mono (fun _ hz y _ => hz y)
  · intro W _ x hx
    rw [hs]
    exact h.image e W x hx
  · intro p _ U hp a
    obtain ⟨g,hg,hg'⟩ := h.localRep p U hp a
    rw [hs]
    refine ⟨g ∘ e.symm,hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
    simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hg'
end Presentation

end Oka.Stein
