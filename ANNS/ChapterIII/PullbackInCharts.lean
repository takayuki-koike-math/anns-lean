module

public import ANNS.ChapterIII.EqualAtlasCurrents

/-! # ANNS III.2.100. The coordinate pullback on any pair of charts for a holomorphic map -/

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
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

theorem potential_congr {Ω : Opens (H n)} {u v : H n → WithBot ℝ}
    (hu : PotentialCurrent.Potential Ω u) (he : EqOn u v Ω) :
    PotentialCurrent.HasPotential (PotentialCurrent.current Ω u) v := by
  have hv : PotentialCurrent.Potential Ω v := by
    apply PotentialCurrent.of_dense (hu.psh.congr Ω.isOpen he)
    intro z hz
    rw [_root_.mem_closure_iff]
    intro W ho hw
    obtain ⟨y,⟨hy,hy'⟩,h⟩ := _root_.mem_closure_iff.mp (hu.dense hz) _
      (ho.inter Ω.isOpen) ⟨hw,hz⟩
    exact ⟨y,hy,show v y ≠ ⊥ from (he hy').symm.trans_ne h⟩
  refine ⟨hv,(PotentialCurrent.current_eq hu hv).mpr ⟨0,fun _ _ ↦ ?_,fun z hz ↦ ?_⟩⟩
  · apply Pluriharmonic.holomorphic
    change AnalyticAt ℂ (fun _ : H n ↦ ((0:ℝ) : ℂ)) _
    exact analyticAt_const
  simp [Plane.ofReal,he hz]

variable {D : Opens Y} {q : Y → WithBot ℝ} {c : Chart Y}

theorem regular_coords (hF : A.Regular B F) (ha : A.Admits a) (hc : B.Admits c)
    (hs : MapsTo F U c.e.source) :
    AnalyticOnNhd ℂ (Chart.coord a c F) (region a U) := by
  intro z hz
  have h := ((coordinates ha hc (a.e.map_target hz.1) (hs hz.2)).mp (hF _)).2
  rwa [a.e.right_inv hz.1] at h

theorem maps_coords (a : Chart X) (hs : MapsTo F U c.e.source) (hm : MapsTo F U D) :
    MapsTo (Chart.coord a c F) (region a U) (region c D) :=
  fun _ hz ↦ mem_coords (hs hz.2) (hm hz.2)

theorem pull_coords (hq : Valid B D q) (hp : Valid A U (q ∘ F))
    (hF : A.Regular B F) (ha : A.Admits a) (hc : B.Admits c)
    (hs : MapsTo F U c.e.source) (hm : MapsTo F U D) :
    PotentialCurrent.Pull (Chart.coord a c F) (localCurrent c D q)
      (localCurrent a U (q ∘ F)) := by
  refine ⟨regular_coords hF ha hc hs,maps_coords _ hs hm,_,⟨hq.local hc,rfl⟩,
    potential_congr (hp.local ha) ?_⟩
  intro z hz
  simp only [Chart.coord,Function.comp_apply,c.e.left_inv (hs hz.2)]

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
