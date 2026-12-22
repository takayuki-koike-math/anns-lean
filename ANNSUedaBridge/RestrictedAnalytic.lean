module

public import ANNSUedaBridge.DirectLimitLegs
public import ANNSUedaBridge.ShrinkingDiscs
public import ANNS.ChapterIII.FiberPowerImage
public import ANNS.ChapterIII.KazamaRestriction

/-! # ANNS IV.1.44. Germs of holomorphic functions as the locally convex limit on cofinal discs. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

theorem res_id (f : Space A) : Kazama.restrict (le_refl A) f = f :=
  values_ext fun z => cut_eval le_rfl f z

theorem res_comp (d : D ≤ A) (e : T ≤ D) (f : Space A) :
    Kazama.restrict e (Kazama.restrict d f) = Kazama.restrict (e.trans d) f :=
  values_ext fun z => by
    change values T (cut e (cut d f)) z = values T (cut (e.trans d) f) z
    rw [cut_eval,cut_eval,cut_eval]

def functions (U : ℕ → Opens ℂ) (h : Antitone U) : Sequence where
  E i := Space (U i)
  move _ _ l := Kazama.restrict (h l)
  same _ x := res_id x
  chain _ _ _ a b x := res_comp (h a) (h b) x

/-- The image of the radius 2⁻ⁱ disc under the coordinate u = w^m. -/
abbrev ball (hm : 0 < m) (i : ℕ) := powerImage (stageDisc i) hm

theorem ball_eq (i : ℕ) : ball hm i = disc false ((radius i)^m) :=
  power_disk hm false (positive i)

theorem decreasing : Antitone (ball hm) := fun _ _ l => Set.image_mono (nested l)

theorem nonempty (i : ℕ) : (0:ℂ) ∈ ball hm i := by
  rw [ball_eq]
  exact mem_disc.mpr ⟨by rw [norm_zero];exact pow_pos (positive i) m,by simp⟩

theorem isRadial (i : ℕ) : Radial (ball hm i) := by
  rw [ball_eq]
  exact disk false (pow_pos (positive i) m)

theorem cofinal {R : ℝ} (hR : 0 < R) : ∃ i,ball hm i ≤ disc false R := by
  have t : Tendsto (fun i => (radius i)^m) atTop (𝓝 0) := by
    simpa only [zero_pow hm.ne'] using tends.pow m
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds hR)).exists
  exact ⟨n,by rw [ball_eq];exact Sharp.subdisk false (le_of_lt hn)⟩

def discs : Sequence := functions (ball hm) (decreasing hm)
abbrev O := (discs hm).Limit

def ofDisc (i : ℕ) : Space (ball hm i) →ₗ[ℂ] O hm := (discs hm).leg i

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
