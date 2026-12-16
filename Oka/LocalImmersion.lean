module

public import Oka.EmbeddingTests
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Recover local coordinates from an immersion of an ambient patch.
The additional image equations are those of the holomorphic retraction. -/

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
variable {d : ℕ} {K B : Set X}
variable [Fintype I] [Fintype J]


section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem inverse_germ {g : V → W} {p : V} (h : AnalyticAt ℂ g p)
    (hi : Function.Injective (fderiv ℂ g p)) :
    ∃ r : W → V, AnalyticAt ℂ r (g p) ∧ ∀ᶠ z in 𝓝 p, r (g z) = z := by
  let d := fderiv ℂ g p
  obtain ⟨u,hu⟩ := d.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L : W →L[ℂ] V := LinearMap.toContinuousLinearMap u
  let F := L ∘ g
  have ha : AnalyticAt ℂ F p := (L.analyticAt _).comp h
  have hf : fderiv ℂ F p = ContinuousLinearMap.id ℂ V := by
    unfold F
    rw [fderiv_comp _ L.differentiableAt h.differentiableAt,L.fderiv]
    ext v
    exact DFunLike.congr_fun hu v
  have hF : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) p := by
    have hf' := ha.hasStrictFDerivAt
    rw [hf] at hf'
    exact hf'
  let e := hF.toOpenPartialHomeomorph F
  have he : (e : V → V) = F := hF.toOpenPartialHomeomorph_coe
  have hs : p ∈ e.source := hF.mem_toOpenPartialHomeomorph_source
  have hr : AnalyticAt ℂ e.symm (e p) := by
    apply e.analyticAt_symm (i := ContinuousLinearEquiv.refl ℂ V) (e.map_source hs)
    · rwa [e.left_inv hs,he]
    · rw [e.left_inv hs,he,hf]; rfl
  refine ⟨e.symm ∘ L,hr.comp_of_eq (L.analyticAt _) (by rw [he]; rfl),?_⟩
  filter_upwards [e.open_source.mem_nhds hs] with z hz
  change e.symm (F z) = z
  rw [← he,e.left_inv hz]

end

theorem Functions.Coordinates.change {s : I → A.Global} {t : J → A.Global}
    (h : A.Coordinates s U) {g : (I → ℂ) → (J → ℂ)} {r : (J → ℂ) → (I → ℂ)}
    (hg : ∀ x ∈ U, AnalyticAt ℂ g (A.tuple s x))
    (hr : ∀ x ∈ U, AnalyticAt ℂ r (A.tuple t x))
    (he : ∀ x ∈ U, g (A.tuple s x) = A.tuple t x)
    (hl : ∀ x ∈ U, r (A.tuple t x) = A.tuple s x) :
    A.Coordinates t U := by
  constructor
  · intro x hx y hy hxy
    exact h.inj hx hy (by rw [← hl x hx,← hl y hy,hxy])
  · intro x hx B hB
    have ht : Tendsto r (𝓝 (A.tuple t x)) (𝓝 (A.tuple s x)) := by
      rw [← hl x hx]
      exact (hr x hx).continuousAt
    filter_upwards [ht.eventually (h.inverse x hx B hB)] with z hz y hy hzy
    exact hz y hy ((hl y hy).symm.trans (congrArg r hzy))
  · intro W i x hx
    obtain ⟨n,f,hf,hm⟩ := h.image _ i x hx
    let F : Fin n ⊕ J → (J → ℂ) → ℂ :=
      Sum.elim (fun l z => f l (r z)) (fun j z => z j - g (r z) j)
    apply join_equations F
    · rintro (l|j)
      · exact (hf l).comp_of_eq (hr x (i hx)) (hl x (i hx))
      · let e : (J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
        exact (e.analyticAt _).sub ((e.analyticAt _).comp
          ((hg x (i hx)).comp_of_eq (hr x (i hx)) (hl x (i hx))))
    · have ht : Tendsto r (𝓝 (A.tuple t x)) (𝓝 (A.tuple s x)) := by
        rw [← hl x (i hx)]
        exact (hr x (i hx)).continuousAt
      filter_upwards [ht.eventually hm] with z hz
      constructor
      · rintro ⟨y,hy,rfl⟩ (l|j)
        · exact hz.mp ⟨y,hy,(hl y (i hy)).symm⟩ l
        · change A.tuple t y j - g (r (A.tuple t y)) j = 0
          rw [hl y (i hy),he y (i hy),sub_self]
      · intro hF
        obtain ⟨y,hy,hzy⟩ := hz.mpr (fun l => hF (.inl l))
        refine ⟨y,hy,?_⟩
        rw [← he y (i hy),hzy]
        exact funext fun j => (sub_eq_zero.mp (hF (.inr j))).symm
  · intro x hx W hw b
    obtain ⟨f,hf,hf'⟩ := h.repr x hx W hw b
    refine ⟨f ∘ r,hf.comp_of_eq (hr x hx) (hl x hx),?_⟩
    filter_upwards [hf',U.isOpen.mem_nhds hx] with y hy hu h'
    exact (hy h').trans (congrArg f (hl y hu).symm)


theorem Cover.ready [SigmaCompactSpace X] (H : IsStein A) (D : LocalDimensionLE A d)
    (hj : 2*d < Fintype.card J) : ∃ t : J → A.Global, Ready t univ := by
  obtain ⟨C⟩ := D.cover
  obtain ⟨t,hi,hu⟩ := C.immersion H hj
  refine ⟨t,hi.injOn,?_⟩
  intro x _
  obtain ⟨i,hi⟩ := C.cover x
  obtain ⟨g,hg,hd,he⟩ := hu i
  let P := C.P i
  obtain ⟨r,hr,hl⟩ := inverse_germ (hg _ (P.inside x hi)) (hd _ (P.inside x hi))
  rw [he _ hi] at hr
  have he' : ∀ᶠ y in 𝓝 x, y ∈ P.U := P.U.isOpen.mem_nhds hi
  obtain ⟨B,hB,ho,hx⟩ := mem_nhds_iff.mp (he'.and
    ((((A.tuple_cont t).tendsto x).eventually hr.eventually_analyticAt).and
      (((A.tuple_cont P.s).tendsto x).eventually hl)))
  let W : Opens X := ⟨B,ho⟩
  have j : W ≤ P.U := fun _ hy => (hB hy).1
  refine ⟨W,hx,(P.chart.restrict j).change (g := g) (r := r) (fun y hy =>
    hg _ (P.inside y (j hy))) (fun _ hy => (hB hy).2.1)
    (fun y hy => he y (j hy)) ?_⟩
  intro y hy
  rw [← he y (j hy)]
  exact (hB hy).2.2

end Oka.Stein
