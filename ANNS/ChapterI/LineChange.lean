module

public import ANNS.ChapterI.LineStars

/-! # A gauge on a refinement descends to every member of the fixed atlas
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CousinData TopologicalSpace
universe u
variable {X ι : Type u} [TopologicalSpace X]
variable {P : Good X ι} {a b : Data P}

def Direct (a b : Data P) : Prop :=
  ∃ d : ι → X → ℂˣ,(∀ i,ContinuousOn (d i) (P.U i)) ∧
    ∀ i j x,x ∈ P.U i → x ∈ P.U j → d i x * a.z i j x = b.z i j x * d j x

def localChange (D : Change a.cocycle b.cocycle X) (i : ι) (k x : X) : ℂˣ :=
  b.z i (D.r k) x * D.ψ k x * a.z (D.l k) i x

theorem localChange_rel {D : Change a.cocycle b.cocycle X} (h : D.Compatible)
    (i j : ι) {k l x : X} (hi : x ∈ P.U i) (hj : x ∈ P.U j)
    (hk : x ∈ D.W k) (hl : x ∈ D.W l) :
    localChange D i k x * a.z i j x = b.z i j x * localChange D j l x := by
  have e : D.ψ k x * a.z (D.l k) (D.l l) x =
      b.z (D.r k) (D.r l) x * D.ψ l x := D.compatible_iff.mp h _ _ _ hk hl
  unfold localChange
  rw [mul_assoc _ (a.z _ _ x),a.law _ _ _ _ (D.left k hk) hi hj,
    ← a.law _ _ _ _ (D.left k hk) (D.left l hl) hj,← mul_assoc,
    mul_assoc (b.z _ _ x) (D.ψ k x),e]
  simp only [← mul_assoc,b.law i _ _ x hi (D.right k hk) (D.right l hl),
    b.law i _ _ x hi hj (D.right l hl)]

theorem direct_of_gauge (D : Change a.cocycle b.cocycle X) (h : D.Compatible) :
    Direct a b := by
  let d := fun i x ↦ localChange D i (D.cover x).choose x
  refine ⟨d,?_,fun i j x hi hj ↦
    localChange_rel h i j hi hj (D.cover x).choose_spec (D.cover x).choose_spec⟩
  intro i
  apply continuousOn_of_locally_continuousOn
  intro y hy
  obtain ⟨k,hk⟩ := D.cover y
  have hc : ContinuousOn (localChange D i k) (P.U i ∩ D.W k) :=
    (((b.cont i (D.r k)).mono (t := P.U i ∩ D.W k)
      (fun _ hx ↦ ⟨hx.1,D.right k hx.2⟩)).mul ((D.cont k).mono inter_subset_right)).mul
      ((a.cont (D.l k) i).mono (t := P.U i ∩ D.W k) (fun _ hx ↦ ⟨D.left k hx.2,hx.1⟩))
  refine ⟨D.W k,D.opened k,hk,hc.congr ?_⟩
  intro x hx
  have e := localChange_rel h i i hx.1 hx.1 (D.cover x).choose_spec hx.2
  rw [show a.z i i x = 1 from a.cocycle.transition_self i hx.1,
      show b.z i i x = 1 from b.cocycle.transition_self i hx.1,mul_one,one_mul] at e
  exact e

theorem gauge_iff : a.ordinary = b.ordinary ↔ Direct a b := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := (show GaugeRelated a.cocycle b.cocycle from Quotient.exact h)
    exact direct_of_gauge D hD
  · rintro ⟨d,hc,h⟩
    let D : Change a.cocycle b.cocycle ι :=
      ⟨P.U,P.op,P.cover,id,id,fun _ ↦ Subset.rfl,fun _ ↦ Subset.rfl,d,hc⟩
    exact Quotient.sound (show GaugeRelated a.cocycle b.cocycle from
      gauge_of_change D (D.compatible_iff.mpr h))

end ANNS.LineClass
