module

public import Oka.FlatLengthCriterion
public import Oka.ModuleSupport

/-! Generic local freeness on reduced bases, selected inside any nonempty open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


theorem frame_empty (h : ZeroOn M U) : Frame (fun j : Empty => (j.elim : Sec M U)) := by
  constructor
  · intro V i x y hy
    rw [h i x]
    exact Submodule.zero_mem _
  · intro V i a _
    exact funext fun j => j.elim

theorem free_zero (h : p ∉ moduleSupport M) : FreeNear M p 0 := by
  obtain ⟨U,hp,he⟩ := not_not.mp h
  exact ⟨U,hp,Empty,inferInstance,Fintype.card_empty,⟨trivialization _ (frame_empty M he)⟩⟩

include hc in
theorem size_zero (hM : M.IsFiniteType) :
    size D c M p = 0 ↔ p ∉ moduleSupport M := by
  refine ⟨fun e => ?_,fun h => size_of_near D c M p b hc (free_zero M p h)⟩
  obtain ⟨V,hp,s,hs⟩ := minimal D c M p b hc hM
  have : IsEmpty (Fin (size D c M p)) := by rw [e]; infer_instance
  refine fun h => h ⟨V,hp,?_⟩
  intro W i t
  choose A j ha d hd using fun y : W => hs.expand i t y.val y.property
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := (SheafOfModules.toSheaf S).obj M
  apply F.eq_of_locally_eq' A W (fun k => homOfLE (j k))
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,ha ⟨y,hy⟩⟩) t 0
  intro k
  change rst M (j k) t = rst M (j k) 0
  rw [← hd,rst_zero,Finset.sum_of_isEmpty]

include b in
theorem dense (N : SheafOfModules.{0} B.R) (hN : Coherent B.R N)
    (U : Set Y) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ y ∈ U, ∃ r, FreeNear N y r := by
  let d := size B.trivialThickening b.scalars N
  have h : ∃ r, ∃ y ∈ U, d y = r := ⟨_,hu.choose,hu.choose_spec,rfl⟩
  obtain ⟨y,hy,he⟩ := Nat.find_spec h
  refine ⟨y,hy,d y,(reduced y b N hN.1 _).mp ?_⟩
  filter_upwards [ho.mem_nhds hy,upper B.trivialThickening b.scalars N b rfl hN y] with z hz e
  exact le_antisymm e (he.trans_le (Nat.find_min' h ⟨z,hz,rfl⟩))

end Oka.Grauert.LocalRank
