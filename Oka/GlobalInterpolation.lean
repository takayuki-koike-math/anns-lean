module

public import Oka.SteinB

/-! Successive one-point interpolation for sections of a coherent analytic module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {M : SheafOfModules.{0} A.R} {E : Tower A}


def Tower.tail (E : Tower A) (k : ℕ) : Tower A where
  P n := E.P (k+n)
  link n := E.link (k+n)
  cover x := by
    obtain ⟨n,hn⟩ := E.cover x
    exact ⟨n,E.mono (Nat.le_add_left n k) hn⟩

namespace Frame
variable (F : Frame E M)

theorem interpolate [T2Space X] (H : IsStein A) (h : Coherent A.R M)
    (p : X) (s : ASec (forgetMod M) (E.L 1)) :
    ∃ (u : Sec M ⊤) (b : F.Row 0), F.ZeroOn {p} 0 b ∧
      rst M (le_top (a := E.L 0)) u = E.down (forgetMod M) s - F.combine 0 b := by
  obtain ⟨ε,ha,ht⟩ := F.solution H h (Set.subsingleton_singleton (a := p))
  choose next hn using ha
  let t : ∀ n, ASec (forgetMod M) (E.L (n+1)) :=
    Nat.rec (motive := fun n => ASec (forgetMod M) (E.L (n+1))) s next
  let d : ∀ n, ASec (forgetMod M) (E.L n) :=
    fun n => E.down (forgetMod M) (t n - E.down (forgetMod M) (t (n+1)))
  have hd : ∀ n, F.Small {p} ε n (d n) := fun n => hn n (t n)
  obtain ⟨c,hc,hc'⟩ := ht d hd
  let v (n : ℕ) := E.down (forgetMod M) (t n) - F.combine n (c n)
  have hv (n : ℕ) : E.down (forgetMod M) (v (n+1)) = v n := by
    dsimp only [v]
    rw [hc' n]
    simp only [d,map_sub]
    abel
  obtain ⟨u,hu⟩ := glue_chain (forgetMod M) E.L E.mono E.cover v hv
  exact ⟨u,c 0,hc 0,hu 0⟩

theorem interpolate_generators [T2Space X] (H : IsStein A) (h : Coherent A.R M)
    (hp : p ∈ E.L 0) :
    ∃ (g : F.J 0 → Sec M ⊤) (m : F.J 0 → F.Row 0),
      (∀ j, F.combine 0 (m j) = rst M le_top (g j)) ∧
      ∀ j i, A.ev ⟨p,hp⟩ (m j i) = if j = i then 1 else 0 := by
  choose g b hb he using fun j => F.interpolate H h p (rst M (E.inc 1) (F.g 0 j))
  refine ⟨g,fun j => (Pi.single j 1 : F.Row 0) - b j,?_,?_⟩
  · intro j
    rw [map_sub,he]
    have e : F.combine 0 (Pi.single j 1) = F.gen 0 j := by
      rw [combine_def]
      simp [Pi.single_apply,ite_smul]
    rw [e]
    have eq := rst_rst M (E.inc 0) (E.inc 1) (F.g 0 j)
    exact congrArg (fun z : ASec (forgetMod M) (E.L 0) => z - F.combine 0 (b j)) eq.symm
  · intro j i
    change A.ev ⟨p,hp⟩ ((Pi.single j 1 : F.Row 0) i - b j i) = _
    rw [map_sub,hb j i _ (mem_singleton p),sub_zero]
    simp [Pi.single_apply,apply_ite,eq_comm]

end Frame

end Oka.Stein
