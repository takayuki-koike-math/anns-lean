module

public import ANNS.ChapterIII.CollarSwitch

/-! # ANNS III.2.158. A uniform interval in a prescribed neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a : Coordinate A}
variable {f g : X × ℝ → X × ℝ} {z : X × ℝ}
variable {S : Set (X × ℝ)} {e h : OpenPartialHomeomorph (X × ℝ) (X × ℝ)}
variable {P : X × ℝ → X}
variable {D : Opens X} {r : ℝ}

def strip (K : Set X) (r : ℝ) := K ×ˢ Icc (-r) r

/-- A uniform closed parameter interval on which the ambient extensions
    are smooth in both directions. The output is confined to D. -/
structure Box (A : Functions X) (v : X → ℝ) (K : Set X)
    (e : OpenPartialHomeomorph (X × ℝ) (X × ℝ)) (D : Opens X) (r : ℝ) : Prop where
  swap : Switch A v K e
  pos : 0 < r
  subset : K ⊆ D
  level : ∀ x ∈ D, x ∈ K ↔ v x = 0
  source : strip K r ⊆ e.source
  inside : ∀ x ∈ strip K r, (e x).1 ∈ D
  smooth : ∀ x ∈ strip K r, InFrame A e x ∧ InFrame A e.symm (e x)

theorem Switch.box (h : Switch A v K e) (d : Coordinates A) (k : IsCompact K)
    (i : K ⊆ D) (g : ∀ x ∈ D, x ∈ K ↔ v x = 0) : ∃ r, Box A v K e D r := by
  let J := {x | x ∈ e.source ∧ (e x).1 ∈ D ∧ InFrame A e x ∧ InFrame A e.symm (e x)}
  have b : zeroSection K ⊆ interior J := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    have y : e x ∈ zeroSection K := by rwa [h.fixed x hx]
    have l : (e x).1 ∈ D := i y.1
    have c := e.continuousAt (h.mem hx)
    filter_upwards [e.open_source.mem_nhds (h.mem hx),c.fst.eventually (D.isOpen.eventually_mem l),
        h.toSmoothAlong.around d hx,c.eventually (h.symm.toSmoothAlong.around d y)] with z hz m t p
    exact ⟨hz,m,t,p⟩
  obtain ⟨S,T,_,o,u,w,a⟩ := generalized_tube_lemma k isCompact_singleton isOpen_interior b
  obtain ⟨r,t,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (o.mem_nhds (w (mem_singleton (0 : ℝ))))
  have j : strip K r ⊆ J := by
    rintro ⟨x,s⟩ ⟨hx,hs⟩
    exact interior_subset (a ⟨u hx,q (by simpa [mem_closedBall,Real.dist_eq,abs_le] using hs)⟩)
  exact ⟨r,h,t,i,g,fun _ hx => (j hx).1,fun _ hx => (j hx).2.1,fun _ hx => (j hx).2.2⟩

def band (e : OpenPartialHomeomorph (X × ℝ) (X × ℝ)) (D : Opens X) (r : ℝ) :
    Opens X :=
  ⟨(fun x => (x,(0:ℝ))) ⁻¹' (e.target ∩ e.symm ⁻¹' ((D : Set X) ×ˢ Ioo (-r) r)),
    (e.symm.continuousOn.isOpen_inter_preimage e.open_target
      (D.isOpen.prod isOpen_Ioo)).preimage (continuous_id.prodMk continuous_const)⟩

namespace Box
variable (b : Box A v K e D r)

include b

theorem height {x : X × ℝ} (i : x ∈ strip K r) : (e x).2 = 0 :=
  (b.swap.height _ (b.source i)).1.trans ((b.level _ (b.subset i.1)).mp i.1)

theorem backward {y : X} (i : y ∈ band e D r) :
    (e.symm (y,0)).1 ∈ K ∧ (e.symm (y,0)).2 ∈ Ioo (-r) r :=
  ⟨(b.level _ i.2.1).mpr (b.swap.symm.height _ i.1).2,i.2.2⟩

theorem forward {x : X × ℝ} (i : x ∈ K ×ˢ Ioo (-r) r) : (e x).1 ∈ band e D r := by
  have j : x ∈ strip K r := ⟨i.1,Ioo_subset_Icc_self i.2⟩
  change ((e x).1,(0:ℝ)) ∈ e.target ∩ e.symm ⁻¹' ((D : Set X) ×ˢ Ioo (-r) r)
  rw [show ((e x).1,(0:ℝ)) = e x from Prod.ext rfl (b.height j).symm]
  exact ⟨e.map_source (b.source j),show e.symm (e x) ∈ (D : Set X) ×ˢ Ioo (-r) r by
    rw [e.left_inv (b.source j)]; exact ⟨b.subset i.1,i.2⟩⟩

end Box

end ANNS.ChapterIII.Bumping.Collar

