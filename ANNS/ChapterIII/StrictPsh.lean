module

public import ANNS.ChapterIII.StrictPerturbation

/-! # ANNS III.2.85. The local lower barrier in Definition III.2.85, including the extended value −∞. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Strict

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

def shift (u : H n → WithBot ℝ) (f : H n → ℝ) : H n → WithBot ℝ := u + Plane.ofReal f

theorem shift_apply (u : H n → WithBot ℝ) (f : H n → ℝ) (x : H n) :
    shift u f x = u x + (f x : WithBot ℝ) := rfl

theorem shift_real (f g : H n → ℝ) : shift (Plane.ofReal f) g = Plane.ofReal (f+g) :=
  funext fun _ ↦ (WithBot.coe_add _ _).symm

theorem shift_twice (u : H n → WithBot ℝ) (f g : H n → ℝ) :
    shift (shift u f) g = shift u (f+g) := by
  ext x
  rw [shift_apply,shift_apply,shift_apply,Pi.add_apply,WithBot.coe_add,add_assoc]

theorem shift_zero (u : H n → WithBot ℝ) : shift u 0 = u := by
  funext x
  simp [shift_apply]

theorem shift_cancel (u : H n → WithBot ℝ) (f : H n → ℝ) : shift (shift u (-f)) f = u := by
  rw [shift_twice,neg_add_cancel,shift_zero]

theorem square_psh (U : Set (H n)) (ho : IsOpen U) (he : 0 < ε) :
    Psh U (Plane.ofReal (ε • square)) := by
  have hc : ContDiffOn ℝ 2 (square (n := n)) U := (smooth_square.of_le (by simp)).contDiffOn
  apply (proposition_2_81 ho (smul_on hc ε)).mpr
  intro y hy
  change (matrix (ε • square) y).PosSemidef
  rw [matrix_smul (hc.contDiffAt (ho.mem_nhds hy))]
  exact ((square_positive y).smul he).posSemidef

def StrictAt (u : H n → WithBot ℝ) (x : H n) : Prop :=
  ∃ V : Set (H n), IsOpen V ∧ x ∈ V ∧
    ∃ ε : ℝ,0 < ε ∧ Psh V (shift u (-(ε • square)))

def StrictOn (U : Set (H n)) (u : H n → WithBot ℝ) : Prop := ∀ x ∈ U, StrictAt u x

theorem StrictAt.congr (h : StrictAt u x) (he : u =ᶠ[𝓝 x] w) : StrictAt w x := by
  obtain ⟨V,ho,hx,ε,hε,hp⟩ := h
  obtain ⟨D,hd,hd',hx'⟩ := _root_.mem_nhds_iff.mp he
  refine ⟨V ∩ D,ho.inter hd',⟨hx,hx'⟩,ε,hε,?_⟩
  exact (hp.mono inter_subset_left).congr (ho.inter hd')
    (fun _ hy ↦ congrArg (· + _) (hd hy.2))

theorem StrictOn.psh (h : StrictOn U u) : Psh U u := by
  apply locality
  intro x hx
  obtain ⟨V,hv,hx',ε,hε,hp⟩ := h x hx
  refine ⟨V,hv,hx',?_⟩
  have e : Psh V (shift (shift u (-(ε • square))) (ε • square)) :=
    hp.add (square_psh V hv hε) hv
  rwa [shift_cancel] at e

theorem definition_2_85 : StrictOn U u ↔ Psh U u ∧ ∀ x ∈ U,StrictAt u x :=
  ⟨fun h ↦ ⟨h.psh,h⟩,And.right⟩

end ANNS.ChapterIII.Plurisubharmonic.Strict
