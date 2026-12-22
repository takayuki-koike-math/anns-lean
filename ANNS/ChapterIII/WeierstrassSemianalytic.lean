module

public import ANNS.ChapterIII.WeierstrassSigns

/-! # Boolean combinations of locally finite analytic sign conditions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge ComplexTangent

variable {X I ι : Type} [TopologicalSpace X] {C : X → Chart X} {S : I → Set X}

/-- Membership is locally determined by finitely many analytic sign tests.
The Boolean rule may vary with the point and with the subset. -/
def Semianalytic (C : X → Chart X) (A : Set X) : Prop :=
  ∀ x, ∃ (J : Type) (_ : Finite J) (F : J → H (C x).dim → ℝ) (D : Set X),
    (∀ j, AnalyticAt ℝ (F j) ((C x).e x)) ∧ D ∈ 𝓝 x ∧
    ∀ y ∈ D, ∀ z ∈ D, (∀ j,
      (F j ((C x).e y) < 0 ↔ F j ((C x).e z) < 0) ∧
      (F j ((C x).e y) ≤ 0 ↔ F j ((C x).e z) ≤ 0)) → (y ∈ A ↔ z ∈ A)

theorem semianalytic_zero {A : Set X} (h : RealZero C A) : Semianalytic C A := by
  intro x
  obtain ⟨F,hF,he⟩ := h x
  refine ⟨Unit,inferInstance,fun _ => F,_,fun _ => hF,he,?_⟩
  intro y hy z hz e
  rw [show y ∈ A ↔ F ((C x).e y) = 0 from hy,show z ∈ A ↔ F ((C x).e z) = 0 from hz]
  have H (r : ℝ) : r = 0 ↔ r ≤ 0 ∧ ¬r < 0 := by rw [not_lt]; exact le_antisymm_iff
  rw [H,H,(e ()).1,(e ()).2]

theorem semianalytic_family (hs : ∀ i, Semianalytic C (S i)) (hl : LocallyFinite S) (x : X) :
    ∃ (J : Type) (_ : Finite J) (F : J → H (C x).dim → ℝ) (D : Set X),
      (∀ j, AnalyticAt ℝ (F j) ((C x).e x)) ∧ D ∈ 𝓝 x ∧
      ∀ y ∈ D, ∀ z ∈ D, (∀ j,
        (F j ((C x).e y) < 0 ↔ F j ((C x).e z) < 0) ∧
        (F j ((C x).e y) ≤ 0 ↔ F j ((C x).e z) ≤ 0)) → ∀ i, (y ∈ S i ↔ z ∈ S i) := by
  obtain ⟨N,hN,hf⟩ := hl x
  let L := {i | (S i ∩ N).Nonempty}
  let _ : Finite L := hf.to_subtype
  choose J hJ F D hF hD he using fun i : L => hs i.val x
  let _ := hJ
  refine ⟨Sigma J,inferInstance,fun p => F p.1 p.2,N ∩ ⋂ i, D i,fun p => hF _ _,
    inter_mem hN (iInter_mem.mpr hD),?_⟩
  intro y hy z hz hyz i
  by_cases hi : i ∈ L
  · let a : L := ⟨i,hi⟩
    exact he a _ (mem_iInter.mp hy.2 a) _ (mem_iInter.mp hz.2 a) (fun j => hyz ⟨a,j⟩)
  exact iff_of_false (fun h => hi ⟨_,h,hy.1⟩) (fun h => hi ⟨_,h,hz.1⟩)

theorem semianalytic_detected {A : Set X} (hs : ∀ i, Semianalytic C (S i))
    (hl : LocallyFinite S) (ha : ∀ y z, (∀ i, y ∈ S i ↔ z ∈ S i) → (y ∈ A ↔ z ∈ A)) :
    Semianalytic C A := by
  intro x
  obtain ⟨J,hJ,F,D,hF,hD,he⟩ := semianalytic_family hs hl x
  exact ⟨J,hJ,F,D,hF,hD,fun y hy z hz e => ha y z (he y hy z hz e)⟩

theorem semianalytic_local_finite {n : ℕ} (ha : RealAtlas C n)
    (hs : ∀ i, Semianalytic C (S i)) (hl : LocallyFinite S)
    (x : X) {O : Set X} (ho : O ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation V κ,
        ∀ i, ∀ {y z : V}, Shared T y z → (y.val ∈ S i ↔ z.val ∈ S i) := by
  obtain ⟨J,hJ,F,D,hF,hD,he⟩ := semianalytic_family hs hl x
  obtain ⟨V,hv,hx,hd,κ,T,hT⟩ := local_signs ha x F hF (inter_mem ho hD)
  exact ⟨V,hv,hx,fun _ hy => (hd hy).1,κ,T,fun i {y z} e =>
    he _ (hd y.property).2 _ (hd z.property).2 (hT e) i⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
