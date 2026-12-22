module

public import ANNS.ChapterIII.WeierstrassRealEquations
public import ANNS.ChapterIII.WeierstrassJointCounts
public import ANNS.ChapterIII.EmbeddedArrangements

/-! # The actual real hypersurface as an induced subcomplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k n : ℕ} {I : Type}

def realZeros (f : Space k → ℝ) (D : Set (Space k)) : Set (Space k) :=
  {x | x ∈ D ∧ f x = 0}

/-- The vertical window contains every real root above its base. -/
structure RealWindow (f : Space k → ℝ) (g : I → Space k → ℝ)
    (U : Set (Base k)) (W : Set ℝ) (a : Base k → Fin n → ℂ)
    (b : I → Fin n → Base k → ℂ) : Prop where
  base : IsOpen U
  center : 0 ∈ U
  origin : a 0 = 0
  interval : IsOpen W
  zero : 0 ∈ W
  coeff : ∀ i, AnalyticOnNhd ℝ (fun y => a y i) U
  rest : ∀ i j, AnalyticOnNhd ℝ (b i j) U
  inside : ∀ y ∈ U, ∀ t : ℝ, (y,(t : ℂ)) ∈ locus a → t ∈ W
  reflect : ∀ y z, (y,z) ∈ locus (family U a) → (y,star z) ∈ locus (family U a)
  main : ∀ x ∈ U ×ˢ W, f x = 0 ↔ (x.1,(x.2 : ℂ)) ∈ locus a
  aux : ∀ x ∈ U ×ˢ W, f x = 0 → ∀ i, g i x = 0 ↔ cutValue b i x.1 (x.2 : ℂ) = 0

variable {f : Space k → ℝ} {g : I → Space k → ℝ} {U : Set (Base k)} {W : Set ℝ}
    {a : Base k → Fin n → ℂ} {b : I → Fin n → Base k → ℂ}

theorem real_window [Finite I] (hf : AnalyticAt ℝ f 0)
    (hn : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), f (0,t) = 0) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {S : Set (Space k)} (hs : S ∈ 𝓝 0) :
    ∃ (n : ℕ) (a : Base k → Fin n → ℂ) (b : I → Fin n → Base k → ℂ)
      (U : Set (Base k)) (W : Set ℝ), RealWindow f g U W a b ∧ U ×ˢ W ⊆ S := by
  obtain ⟨n,a,b,ha,h0,hb,hr,he⟩ := real_equations hf hn hg
  have hp : Tendsto Prod.fst (𝓝 (0 : Base k × ℂ)) (𝓝 (0 : Base k)) :=
    continuous_fst.continuousAt
  have h1 := hp.eventually (eventually_all.mpr (fun j => (ha j).eventually_analyticAt))
  have h2 := hp.eventually (eventually_all.mpr (fun i =>
    eventually_all.mpr (fun j => (hb i j).eventually_analyticAt)))
  let r : Base k × ℂ → Space k := fun x => (x.1,x.2.re)
  have ht : Tendsto r (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)).tendsto 0
  obtain ⟨A,B,ho,hc,hw,hz,hd,hi⟩ := small_box
    (continuousAt_pi.mpr fun j => (ha j).continuousAt) h0
    (inter_mem (ht (inter_mem hs he)) (inter_mem hr (inter_mem h1 h2)))
  let D := Complex.ofReal ⁻¹' B
  have hd' (x : Space k) (hx : x ∈ A ×ˢ D) :
      x ∈ S ∧ (f x = 0 ↔ (x.1,(x.2 : ℂ)) ∈ locus a) ∧
         (f x = 0 → ∀ i, g i x = 0 ↔ cutValue b i x.1 (x.2 : ℂ) = 0) :=
    (hd (a := (x.1,(x.2 : ℂ))) ⟨hx.1,hx.2⟩).1
  refine ⟨n,a,b,A,D,⟨ho,hc,h0,hw.preimage Complex.continuous_ofReal,
    show Complex.ofReal 0 ∈ B by rwa [Complex.ofReal_zero],?_,?_,?_,?_,
    fun x hx => (hd' x hx).2.1,fun x hx => (hd' x hx).2.2⟩,fun x hx => (hd' x hx).1⟩
  · exact fun i y hy => (hd (a := (y,0)) ⟨hy,hz⟩).2.2.1 i
  · exact fun i j y hy => (hd (a := (y,0)) ⟨hy,hz⟩).2.2.2 i j
  · exact fun y hy t h => hi y hy _ h
  · intro y z hy
    exact (hd (a := (y.val,z)) ⟨y.property,hi _ y.property _ hy⟩).2.1 hy

def RealWindow.embed (h : RealWindow f g U W a b) (x : realZeros f (U ×ˢ W)) :
    locus (family U a) :=
  ⟨(⟨x.val.1,x.property.1.1⟩,x.val.2),(h.main _ x.property.1).mp x.property.2⟩

theorem RealWindow.embedding (h : RealWindow f g U W a b) : IsEmbedding h.embed := by
  let r : locus (family U a) → Space k := fun x => (x.val.1.val,x.val.2.re)
  have hr : Continuous r :=
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (Complex.continuous_re.comp (continuous_snd.comp continuous_subtypeVal))
  have hc : Continuous h.embed := by unfold embed; fun_prop
  have he : IsEmbedding (r ∘ h.embed) := IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp hc hr he

theorem RealWindow.image (h : RealWindow f g U W a b) :
    range h.embed = realPart (family U a) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact Complex.conj_ofReal _
  intro hx
  have he : (x.val.2.re : ℂ) = x.val.2 := Complex.conj_eq_iff_re.mp hx
  have hr : (x.val.1.val,(x.val.2.re : ℂ)) ∈ locus a := by
    rw [he]
    exact x.property
  have hm : (x.val.1.val,x.val.2.re) ∈ U ×ˢ W :=
    ⟨x.val.1.property,h.inside _ x.val.1.property _ hr⟩
  exact ⟨⟨_,hm,(h.main _ hm).mpr hr⟩,Subtype.ext (Prod.ext rfl he)⟩

theorem RealWindow.traces (h : RealWindow f g U W a b)
    {ι : Type} {T : Triangulation U ι} (ht : Stratifies (family U a) (marks U b) T) :
    ∃ κ : Type, ∃ R : Triangulation (realZeros f (U ×ˢ W)) κ,
      ∀ i, OnFaces R {x | g i x.val = 0} := by
  have ha : Continuous (family U a) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
      (h.coeff i y.val y.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have hb : ∀ i j, Continuous (marks U b i j) :=
    fun i j => continuous_iff_continuousAt.mpr fun y =>
      (h.rest i j y.val y.property).continuousAt.comp continuous_subtypeVal.continuousAt
  obtain ⟨R,hr,hc⟩ := ht.with_real ha hb h.reflect
  rw [← h.image] at hr
  obtain ⟨P,hp⟩ := hr.embedded_cells h.embedding
  refine ⟨_,P,fun i => ?_⟩
  have eq : {x : realZeros f (U ×ˢ W) | g i x.val = 0} =
      h.embed ⁻¹' cut (family U a) (marks U b) i :=
    Set.ext (fun x => h.aux _ x.property.1 x.property.2 i)
  rw [eq]
  exact ⟨(hc i).closed.preimage h.embedding.continuous,fun hx => (hc i).shared (hp hx)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
