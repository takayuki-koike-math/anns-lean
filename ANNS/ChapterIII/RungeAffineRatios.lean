module

public import ANNS.ChapterIII.RungeFirstSection

/-! # ANNS III.2.179. Affine coordinates coincide with section quotients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveAtlas KodairaEmbedding
variable {L : HolBundle.Object A 1} {n : ℕ}

open Ohsawa

variable (τ : Global L) {T : H (n+1) →ₗ[ℂ] Global L} {P : X → ℙ ℂ (H (n+1))}
    (ht : T (Pi.single 0 1) = τ) (hp : Realizes T P)
    (hs : ∀ x, x ∈ U ↔ ev L x τ ≠ 0)

include hp ht hs in
theorem affine_locus (x : X) :
    x ∈ U ↔ P x ∈ (affine (pivot (0:Fin (n+1)))).e.source := by
  obtain ⟨i,hi⟩ := L.data.cover x
  let e := L.data.localFrame i
  obtain ⟨hn,he⟩ := hp.sections e x hi
  rw [hs,he]
  change _ ↔ Projectivization.mk ℂ _ hn ∈ chartDomain (lead (pivot 0))
  rw [mem_chartDomain_mk]
  change _ ↔ evalFrame L e x (T (Pi.single 0 1)) ≠ 0
  rw [ht]
  exact (eval_zero_iff L e hi τ).not.symm

def readSection (hs : ∀ x, x ∈ U ↔ ev L x τ ≠ 0) (v : Global L) : U → ℂ :=
  fun x => evalFrame L (sectionFrame τ (fun y hy => (hs y).mp hy)) x.val v

include hp ht in
theorem affine_eval (i : Fin n) :
    (fun x : U => (affine (pivot (0:Fin (n+1)))).e (P x.val) i) =
      readSection τ hs (T (Pi.single ((0:Fin (n+1)).succAbove i) 1)) := by
  funext x
  let hn := fun (y : X) (hy : y ∈ U) => (hs y).mp hy
  let e := sectionFrame τ hn
  obtain ⟨hw,he⟩ := hp.sections e x.val x.property
  rw [he]
  change ratios (pivot 0) (Projectivization.mk ℂ _ hw) i = _
  rw [ratios_pivot]
  have ho : coords T e x.val 0 = 1 := by
    change evalFrame L e x.val (T _) = _
    rw [ht,section_read τ hn x.property]
  rw [ho,div_one]
  rfl

theorem approximation [T2Space X] [CompactSpace X] [Nonempty X]
    (h : Interpolates L) (S : Subalgebra ℂ (U → ℂ))
    (hm : ∀ v : Global L,readSection τ hs v ∈ S)
    (hf : ∀ x ∈ U,A.Good f x) {K : Set U} (hk : IsCompact K) (he : 0 < ε) :
    ∃ g ∈ S,∀ x ∈ K,‖f x.val - g x‖ < ε := by
  obtain ⟨m,W,Q,hw,hq⟩ := realizes_first h τ
  have hQ : A.ProperEmbedding (standard m) Q :=
    ⟨hq.embedding,hq.embedding.embedding.continuous.isProperMap⟩
  apply approximate_affine S hQ (standard_chart 0) rfl (affine_locus τ hw hq hs) _ hf hk he
  intro i
  rw [affine_eval τ hw hq hs i]
  apply hm

end ANNS.ChapterIII.CurveRunge
