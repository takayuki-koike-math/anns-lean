module

public import ANNS.ChapterIII.PluriharmonicWindows

/-! # ANNS III.2.77. Local decomposition into a holomorphic and an antiholomorphic function on connected open sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Metric

def SplitOn (A : Atlas X) (f : X → ℂ) (U : Set X) : Prop :=
  ∃ g k : X → ℂ, (∀ y ∈ U, A.Good g y) ∧ A.AntiholomorphicOn k U ∧ EqOn f (g+k) U

def AsRealPart (A : Atlas X) (u : X → ℝ) (U : Set X) : Prop :=
  ∃ g : X → ℂ, (∀ y ∈ U, A.Good g y) ∧ ∀ y ∈ U, u y = (g y).re

theorem SplitOn.pluri (hs : A.SplitOn f U) (ho : IsOpen U) : A.PluriharmonicOn f U := by
  obtain ⟨_,_,hg,hk,he⟩ := hs
  exact fun y hy ↦ ((hg y hy).pluri.add (hk y hy).pluri).congr
    (he.symm.eventuallyEq_of_mem (ho.mem_nhds hy))

theorem SplitOn.real (hs : A.SplitOn f U) : A.AsRealPart (fun y ↦ (f y).re) U := by
  obtain ⟨g,k,hg,hk,he⟩ := hs
  refine ⟨g + fun y ↦ conj (k y),fun y hy ↦ (hg y hy).add (hk y hy),?_⟩
  intro y hy
  simp [he hy]

theorem AsRealPart.pluri {u : X → ℝ} (hs : A.AsRealPart u U) (ho : IsOpen U) :
    A.PluriharmonicOn (fun y ↦ (u y : ℂ)) U := by
  obtain ⟨g,hg,he⟩ := hs
  intro y hy
  apply (hg y hy).real_pluri.congr
  filter_upwards [ho.mem_nhds hy] with z hz
  exact congrArg Complex.ofReal (he z hz).symm

theorem PluriharmonicOn.split_near (hf : A.PluriharmonicOn f U)
    (ho : IsOpen U) (hx : x ∈ U) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ _root_.IsConnected V ∧ V ⊆ U ∧ A.SplitOn f V := by
  let a := A.chart x
  have ha := A.admits_chart x
  have h : On (coordsOn a U) (f ∘ a.e.symm) := pluri_chart_on ha hf
  obtain ⟨r,hr,hs,g,k,hg,hk,he⟩ := h.local_split (open_coords a ho) (mem_coords (A.mem x) hx)
  obtain ⟨hm,hop,hc,hu,hv,hi⟩ :=
    connected_window (A.mem x) isOpen_ball (convex_ball _ _) hs (mem_ball_self hr)
  refine ⟨_,hm,hop,hc,hu,g ∘ a.e,k ∘ a.e,?_,?_,?_⟩
  · exact fun _ hy ↦ good_back ha (hv hy) (hg _ (hi hy))
  · exact fun _ hy ↦ good_back ha (hv hy) (v := fun z ↦ conj (k z)) (hk _ (hi hy))
  intro y hy
  have hh := he (hi hy)
  rw [Function.comp_apply,a.e.left_inv (hv hy)] at hh
  exact hh

theorem proposition_2_77_complex (A : Atlas X) (f : X → ℂ) (ho : IsOpen U) :
    A.PluriharmonicOn f U ↔
      ∀ x ∈ U, ∃ V, x ∈ V ∧ IsOpen V ∧ _root_.IsConnected V ∧ V ⊆ U ∧ A.SplitOn f V := by
  refine ⟨fun h _ hx ↦ h.split_near ho hx,fun h x hx ↦ ?_⟩
  obtain ⟨_,hx',hv,_,_,hh⟩ := h x hx
  exact hh.pluri hv x hx'

theorem proposition_2_77 (A : Atlas X) (u : X → ℝ) (ho : IsOpen U) :
    A.PluriharmonicOn (fun y ↦ (u y : ℂ)) U ↔
      ∀ x ∈ U, ∃ V, x ∈ V ∧ IsOpen V ∧ _root_.IsConnected V ∧ V ⊆ U ∧ A.AsRealPart u V := by
  constructor
  · intro h x hx
    obtain ⟨V,hx',hv,hc,hu,hh⟩ := h.split_near ho hx
    exact ⟨V,hx',hv,hc,hu,hh.real⟩
  intro h x hx
  obtain ⟨_,hx',hv,_,_,hh⟩ := h x hx
  exact hh.pluri hv x hx'

end Atlas

end ANNS.ChapterIII.ComplexGeometry
