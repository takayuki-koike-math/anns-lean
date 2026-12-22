module

public import ANNS.ChapterIII.UniformSheet

/-! # ANNS III.2.176. Two regular sheets over a common disc detect failure of univalence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

namespace Pole

variable {p : X} (P : Pole A p F)

/-- An open subset of a single scalar chart on which the meromorphic function is injective. -/
structure Sheet (b₁ : A.Pure 1) (p : X) (F : X → ℂ) where
  base : X
  s : Set X
  subset : s ⊆ (chart b₁ base).source
  isOpen : IsOpen s
  finite : p ∉ s
  injective : InjOn F s

variable [T2Space X] [PreconnectedSpace X] {W : Set X}

include P in
theorem patch (b₁ : A.Pure 1) (hx : x ≠ p) (hW : W ∈ 𝓝 x) :
    ∃ S : Sheet b₁ p F, S.s ⊆ W ∧ S.s.Nonempty := by
  obtain ⟨S,hS,ho,hn,hi⟩ := P.sheet b₁ hx (inter_mem (inter_mem hW (isOpen_ne.mem_nhds hx))
    ((chart b₁ x).open_source.mem_nhds (TranslationCurve.center b₁ x)))
  exact ⟨⟨x,S,hS.trans inter_subset_right,ho,fun h => (hS h).1.2 rfl,hi⟩,fun _ h =>
    (hS h).1.1,hn⟩

include P in
theorem two_sheets (b₁ : A.Pure 1) (hi : ¬ InjOn F {p}ᶜ) :
    ∃ (S T : Sheet b₁ p F) (z : ℂ) (r : ℝ), 0 < r ∧ Disjoint S.s T.s ∧
      closedBall z r ⊆ F '' S.s ∩ F '' T.s := by
  unfold InjOn at hi
  push Not at hi
  obtain ⟨x,hx,y,hy,hxy,hne⟩ := hi
  obtain ⟨B,C,hB,hC,hxB,hyC,hBC⟩ := t2_separation hne
  have hxn : F '' (C ∩ {p}ᶜ) ∈ 𝓝 (F x) := by
    rw [hxy]
    exact P.nhds b₁ hy (image_mem_map (inter_mem (hC.mem_nhds hyC) (isOpen_ne.mem_nhds hy)))
  obtain ⟨S,hS,u,hu⟩ :=
    P.patch b₁ hx (inter_mem (hB.mem_nhds hxB) ((P.good _ hx).continuousAt hxn))
  have ho := P.opens b₁ S.isOpen S.finite
  obtain ⟨v,hv,he⟩ := (show F u ∈ F '' (C ∩ {p}ᶜ) from (hS hu).2)
  have hwF : F v ∈ F '' S.s := ⟨u,hu,he.symm⟩
  obtain ⟨T,hT,t,ht⟩ :=
    P.patch b₁ hv.2 (inter_mem (hC.mem_nhds hv.1) ((P.good _ hv.2).continuousAt (ho.mem_nhds hwF)))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.inter (P.opens b₁ T.isOpen T.finite)).mem_nhds
      (show F t ∈ F '' S.s ∩ F '' T.s from ⟨(hT ht).2,mem_image_of_mem _ ht⟩))
  exact ⟨S,T,_,r,hr,hBC.mono (hS.trans inter_subset_left) (hT.trans inter_subset_left),hsub⟩

end Pole

end ANNS.ChapterIII.Uniformization
