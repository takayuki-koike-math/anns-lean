module

public import Oka.FrameSeries

/-! Extending sections through an exhaustion while preserving their class modulo the point ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


variable {E : Exhaustion R D} [Fintype I] (e : V ≃L[ℂ] (I → ℂ)) (p : D)

def correction (b : I → Vec M Unit U) : Vec M Unit U :=
  ∑ i, res (le_top (a := U)) (coords e p.val D i) • b i

omit [FiniteDimensional ℂ V] in
theorem rest_correction (j : W ≤ U) (b : I → Vec M Unit U) :
    rest M j (correction e p b) = correction e p (fun i => rest M j (b i)) := by
  simp only [correction,map_sum,rest_smul,res_res]

theorem point_next (F : Frames E M) (h : Coherent (OX D) M)
    (n : ℕ) (s : Vec M Unit (E.L (n+2))) :
    ∃ (t : Vec M Unit (E.L (n+3))) (b : I → Vec M Unit (E.L (n+1))),
      rest M (E.inc (n+1)) s =
        rest M (Frames.shrink E (n+1)) t + correction e p b := by
  let g := cutRows (E.inc (n+2)) (F.g (n+1))
  have hg : Spans (all M) le_top g := (F.span _).restrict _
  have hl : Lifts D (E.K (n+2)) := (on_brick D (E.brick (n+2))).2
  obtain ⟨U,hu,i,c,hc⟩ := hl.represent h (E.inner (n+2)) hg (s := s) trivial
  obtain ⟨W,hw,j,a,b,hb⟩ := row_rep e p.val hl hu c
  let k := region_le ((E.outer (n+1)).trans hw)
  let t := combine (F.g (n+1)) (pull le_top a)
  let d := fun l => combine (cutRows j (cutRows i g)) (b l)
  refine ⟨t,fun l => rest M k (d l),?_⟩
  have hf : rest M (j.trans i) s =
      rest M ((j.trans i).trans (E.inc (n+2))) t + correction e p d := by
    rw [← rest_rest i j,← hc,rest_combine,hb,map_add,map_sum]
    simp only [t,rest_combine,cut_cut,pull_pull,map_smul,correction,d,g]
  have h' := congrArg (rest M k) hf
  rwa [map_add,rest_rest,rest_rest,rest_correction] at h'

theorem differences (E : Exhaustion R D) (h : Coherent (OX D) M)
    (d : ∀ n, Vec M Unit (E.L (n+1))) :
    ∃ c : ∀ n, Vec M Unit (E.L n),
      ∀ n, c n = rest M (E.inc n) (d n) + rest M (E.inc n) (c (n+1)) := by
  obtain ⟨F⟩ := frames E h
  choose m H hl hh hm using F.link h
  obtain ⟨ε,he,hr⟩ := F.weights hh
  obtain ⟨c,hc⟩ := E.differences (F.approx h he) (Frames.sum hl hm he hr) (fun n => d n ())
  refine ⟨fun n => col (M := M) (c n),?_⟩
  intro n
  funext u
  cases u
  exact hc n

theorem point_global (E : Exhaustion R D) (h : Coherent (OX D) M) (s : Vec M Unit (E.L 2)) :
    ∃ (u : Vec M Unit (⊤ : Opens D)) (b : I → Vec M Unit (E.L 0)),
      rest M le_top u = rest M (Frames.shrink E 0) s - correction e p b := by
  obtain ⟨F⟩ := frames E h
  choose next b hb using point_next e p F h
  let t : ∀ n, Vec M Unit (E.L (n+2)) :=
    Nat.rec (motive := fun n => Vec M Unit (E.L (n+2))) s next
  let d := fun n => b n (t n)
  choose c hc using fun i => differences E h (fun n => d n i)
  let a := fun n i => c i n
  let z := fun n => rest M (Frames.shrink E n) (t n) - correction e p (a n)
  have he (n : ℕ) : rest M (E.inc n) (z (n+1)) = z n := by
    have ht := congrArg (rest M (E.inc n)) (hb n (t n))
    change rest M _ (rest M _ (t n)) = rest M _ (rest M _ (t (n+1)) +
      correction e p (d n)) at ht
    rw [map_add,rest_rest,rest_rest,rest_correction] at ht
    have ha : correction e p (a n) =
        correction e p (fun i => rest M (E.inc n) (d n i)) +
          correction e p (fun i => rest M (E.inc n) (a (n+1) i)) := by
      unfold correction
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (congrArg (fun w => res (le_top (a := E.L n)) (coords e p.val D i) • w)
        (hc i n)).trans (smul_add _ _ _)
    dsimp only [z]
    rw [map_sub,rest_rest,rest_correction,ha]
    rw [show rest M (Frames.shrink E n) (t n) = _ from ht]
    abel
  obtain ⟨u,hu⟩ := glue_chain (ab M) E.L E.mono E.cover (fun n => z n ())
    (fun n => congrFun (he n) ())
  refine ⟨col (M := M) u,a 0,?_⟩
  funext v
  cases v
  exact hu 0

end Oka.Cartan.Sec
