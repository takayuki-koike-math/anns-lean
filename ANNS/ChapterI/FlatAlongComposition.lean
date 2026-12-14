module

public import ANNS.ChapterI.FlatAlong

/-! # I.8.42. Composition and the map on the literal pullback bundle. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology


namespace ANNS.FlatMaps

open CousinData
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {ι κ M N G : Type*} [TopologicalSpace M] [TopologicalSpace N] [Group G] [TopologicalSpace G]
    {c : Cocycle ι M G} {d : Cocycle κ N G} {f : N → M}


namespace Along

theorem eq_of_val {P Q : Along c d f} (h : ∀ y,P.val y=Q.val y) : P=Q := by
  cases P
  cases Q
  congr
  exact funext h

variable {Y τ : Type*} [TopologicalSpace Y] {e : Cocycle τ Y G} {g : Y → N}
    (P : Along c d f) (Q : Along d e g)

theorem change_comp (i : ι) (j : κ) (k : τ) {x : Y} (hj : g x ∈ d.U j) :
    change c e (f ∘ g) (fun z ↦ Q.val z * P.val (g z)) i k x=
      change d e g Q.val j k x*change c d f P.val i j (g x) := by
  unfold change
  simp only [comp_apply]
  erw [d.transition_inverse _ _ (d.cover (g x)).choose_spec hj]
  group

def comp (hg : Continuous g) : Along c e (f ∘ g) where
  val x := Q.val x * P.val (g x)
  parallel i k x hi hk := by
    obtain ⟨j,hj⟩ := d.cover (g x)
    filter_upwards [(hg.tendsto x).eventually ((d.isOpen_U j).eventually_mem hj),
      Q.parallel _ _ x hj hk,(hg.tendsto x).eventually (P.parallel i j (g x) hi hj)] with z hz hq hp
    rw [P.change_comp Q i j k hz,P.change_comp Q i j k hj,hq,hp]

def onBundle (hf : Continuous f) : Along (c.pullback ⟨f,hf⟩) d id where
  val := P.val
  parallel := P.parallel

end Along

end ANNS.FlatMaps
