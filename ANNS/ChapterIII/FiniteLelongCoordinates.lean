module

public import ANNS.ChapterIII.FiniteLelongDisk

/-! # ANNS III.2.103. Local finiteness of positive Lelong levels in a one-dimensional chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open InnerProductSpace
open scoped Laplacian ENat

variable {f : ℂ → ℂ} {z : ℂ} {w : ℂ → WithBot ℝ} {U : Set ℂ}

theorem chart_finite {v : (Fin 1 → ℂ) → WithBot ℝ} {p : Fin 1 → ℂ}
    (hv : Valid v p) (hc : 0 < c) :
    ∃ V ∈ 𝓝 p,(V ∩ {z | c ≤ number v z}).Finite := by
  let e : Fin 1 → ℂ := fun _ ↦ 1
  let L := line 0 e
  let G : (Fin 1 → ℂ) → ℂ := fun z ↦ z 0
  have gl (z) : G (L z) = z := by simp [G,L,e,line]
  have lg (z) : L (G z) = z := by
    ext i
    rw [Fin.eq_zero i]
    exact gl (G z)
  have hg : Continuous G := continuous_apply _
  have hl := line_cont 0 e
  have he : e ≠ 0 := fun eq ↦ one_ne_zero (α := ℂ) (congrFun eq 0)
  obtain ⟨D,ho,hp,hu,hd⟩ := hv
  obtain ⟨r,M,hw⟩ := window hu (ho.mem_nhds hp)
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hl.continuousAt (x := G p) (show closedBall p r ∈ 𝓝 (L (G p)) by
      rw [lg]; exact closedBall_mem_nhds _ hw.radius))
  let V := G ⁻¹' ball (G p) (R/4)
  have hn : V ∈ 𝓝 p := hg.continuousAt (ball_mem_nhds _ (by positivity))
  obtain ⟨y,hy,hy'⟩ := _root_.mem_closure_iff.mp (hd hp) V (isOpen_ball.preimage hg)
    (mem_of_mem_nhds hn)
  have hh := disk_finite (ho.preimage hl) (hu.slice 0 e he) hc hR
    (fun _ hz ↦ hw.inside (hb hz)) (y := G y) hy
    (by change v (L (G y)) ≠ ⊥; rw [lg]; exact hy')
    (M := M) (fun z hz ↦ hw.bounded _ (hb (sphere_subset_closedBall hz)))
  refine ⟨V ∩ D,inter_mem hn (ho.mem_nhds hp),(hh.image L).subset ?_⟩
  rintro z ⟨⟨hz,hz'⟩,hn'⟩
  have hv' : Valid v z := ⟨D,ho,hz',hu,hd⟩
  have hr : Rate v (L (G z)) c := by rw [lg]; exact hv'.iff.mpr hn'
  exact ⟨G z,⟨hz,hr.precomp (g := G) hc.le (line_analytic 0 e _).differentiableAt
    (Eventually.of_forall gl)⟩,lg z⟩

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
