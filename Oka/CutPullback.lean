module

public import Oka.CutTaylor

/-! Open mapping for restriction along a continuous map. A surjective pullback of regular functions lifts null families. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] {B : Functions Y} {V : Opens Y}



include sm in
theorem hol_lift (bm : Smooth B) (j : L → V) (hj : Continuous j)
    (pull : ∀ b : Coeff B.R V, ∃ a : Coeff A.R L, ∀ p : L, A.ev p a = B.ev (j p) b)
    (ext : ∀ a : Coeff A.R L, ∃ b : Coeff B.R V, ∀ p : L, B.ev (j p) b = A.ev p a)
    {y : ℕ → Coeff A.R L} (hy : UniformNull A y) :
    ∃ x : ℕ → Coeff B.R V, UniformNull B x ∧ ∀ i p, B.ev (j p) (x i) = A.ev p (y i) := by
  choose f hf using pull
  let b : Coeff B.R V →+ Coeff A.R L := {
    toFun := f
    map_zero' := A.ext fun p => by simp [hf]
    map_add' := fun _ _ => A.ext fun p => by simp [hf] }
  have onto : Function.Surjective b := by
    intro a
    obtain ⟨u,hu⟩ := ext a
    exact ⟨u,A.ext fun p => (hf _ _).trans (hu p)⟩
  let _ := (hol sm L).metric
  let _ := (hol sm L).iso
  let _ := (hol sm L).complete
  let _ := (hol bm V).metric
  let _ := (hol bm V).iso
  let _ := (hol bm V).complete
  let _ := (hol bm V).separable
  have hc : Continuous b := by
    apply (hol_emb sm L).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro K
    let H := K.map _ hj
    let i : C(K,H) := ⟨fun x => ⟨_,mem_image_of_mem _ x.property⟩,
      (hj.comp continuous_subtypeVal).subtype_mk _⟩
    have eq (a : Coeff B.R V) : samples A L (b a) K = (samples B V a H).comp i :=
      ContinuousMap.ext fun x => hf _ _
    simp only [Function.comp_def,eq]
    exact (ContinuousMap.continuous_precomp i).comp ((continuous_apply H).comp
      (hol_emb bm V).continuous)
  obtain ⟨x,hx,he⟩ := Series.lift_null b onto hc ((hol_zero sm _).mpr hy)
  exact ⟨x,(hol_zero bm _).mp hx,fun i p => (hf (x i) p).symm.trans (congrArg (A.ev p) (he i))⟩

open Metric
variable {s : Coeff A.R U} {k : L ≤ U}

include sm in
theorem Realization.extend_null (R : Realization s k) (h : OpenCut A s k)
    {y : ℕ → Coeff A.R L} (hy : UniformNull A y) :
    ∃ F : ℕ → (Fin R.n → ℂ) × ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (F i) (tube (Fin R.n → ℂ))) ∧
      (∀ i (p : L), F i (R.j (Opens.inclusion k p),A.ev (Opens.inclusion k p) s) =
        A.ev p (y i)) ∧
      ∀ (K : Compacts U) (r : ℝ), r < 1 →
        ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ Tendsto C atTop (𝓝 0) ∧
          ∀ i (p : K) z, z ∈ sphere (0:ℂ) r → ‖F i (R.j p.val,z)‖ ≤ C i := by
  let E := (Fin R.n → ℂ) × ℂ
  let D := tube (Fin R.n → ℂ)
  let _ := D.isOpen.locallyCompactSpace
  let B := manifold E D
  let V : Opens D := ⊤
  let G (a : Coeff B.R V) := functionOfSection D V (E := E) a
  have hG (a) : AnalyticOnNhd ℂ (G a) D := by
    simpa only [ambientOpen_top] using functionOfSection_analytic D ⊤ (E := E) a
  let j (p : L) : V := ⟨⟨(R.j (Opens.inclusion k p),A.ev (Opens.inclusion k p) s),
    (h _).mp p.property⟩,trivial⟩
  have ht : Continuous (Opens.inclusion k) := continuous_subtypeVal.subtype_mk _
  have hj : Continuous j :=
    (((R.cont.comp ht).prodMk ((A.cont s).comp ht)).subtype_mk _).subtype_mk _
  have pull (a : Coeff B.R V) : ∃ b : Coeff A.R L, ∀ p : L, A.ev p b = B.ev (j p) a := by
    obtain ⟨f,hf,he⟩ := R.lift
    let g (v) := G a (v,f v)
    have hg (p : L) : AnalyticAt ℂ g (R.j (Opens.inclusion k p)) := by
      let v := R.j (Opens.inclusion k p)
      have hm : (v,f v) ∈ D := by
        change ‖f (R.j (Opens.inclusion k p))‖ < 1
        rw [he]
        exact (h _).mp p.property
      exact (hG a _ hm).comp_of_eq (analyticAt_id.prod (hf v trivial)) rfl
    obtain ⟨b,hb⟩ := R.pull k g hg
    refine ⟨b,fun p => ?_⟩
    rw [hb]
    unfold g
    rw [he]
    exact functionOfSection_value D V a (j p)
  have ext (b : Coeff A.R L) : ∃ a : Coeff B.R V, ∀ p : L, B.ev (j p) a = A.ev p b := by
    obtain ⟨F,hF,he⟩ := R.extend b
    exact ⟨sectionOfAnalytic D ⊤ F (by rw [ambientOpen_top]; exact hF),he⟩
  obtain ⟨x,hx,e⟩ := hol_lift sm (Poly.smooth D) j hj pull ext hy
  refine ⟨fun i => G (x i),fun i => hG _,fun i p =>
    (functionOfSection_value D V (x i) (j p)).trans (e i p),?_⟩
  intro K r hr
  let u (p : K × sphere (0:ℂ) r) : V :=
    ⟨⟨(R.j p.1.val,p.2.val),by
      change ‖p.2.val‖ < 1
      have eq : ‖p.2.val‖ = r := by simp
      exact eq.trans_lt hr⟩,trivial⟩
  have hu : Continuous u :=
    (((R.cont.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).subtype_mk _
  let S : Compacts V := ⟨range u,isCompact_range hu⟩
  refine ⟨fun i => ‖samples B V (x i) S‖,fun _ => norm_nonneg _,
    tendsto_zero_iff_norm_tendsto_zero.mp (hx S),?_⟩
  intro i p z hz
  let a := u (p,⟨z,hz⟩)
  have eq : G (x i) (R.j p.val,z) = B.ev a (x i) := functionOfSection_value D V (x i) a
  exact (congrArg (‖·‖) eq).trans_le <|
    ContinuousMap.norm_coe_le_norm (samples B V (x i) S) ⟨a,mem_range_self _⟩

end Oka.Grauert.Cut
