module

public import ANNS.ChapterIII.KazamaFormPatching
public import ANNS.ChapterIII.KazamaSmoothPrimitive
public import ANNS.ChapterIII.KazamaChangeOfRepresentatives

/-! # ANNS III.2.203. The two-open test for the existence of double potentials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open scoped ContDiff TensorProduct
open Filter Set
variable {x : X} {f g : X → ℂ}

variable (b : A.Pure n) (c : U ⊔ W = ⊤)
include b c

/-- Correct the two local primitives by a pair of functions of zero Hessian. -/
theorem potential_of_split [T2Space X] [SigmaCompactSpace X]
    (hu : Subsingleton (Along.ambient (holoSheaf A) U 1))
    (hw : Subsingleton (Along.ambient (holoSheaf A) W 1)) (k : KernelSplit A U W) :
    Potential A := by
  apply (potential_iff A).mpr
  intro v hv
  have hv' (T : Opens X) : anti (cut (le_top : T ≤ ⊤) v) = 0 := by
    rw [← cut_anti,hv,map_zero]
  obtain ⟨l,hl⟩ := solve_scalar hu _ (hv' U)
  obtain ⟨r,hr⟩ := solve_scalar hw _ (hv' W)
  change anti l = cut le_top v at hl
  change anti r = cut le_top v at hr
  let i : U ⊓ W ≤ U := inf_le_left
  let j : U ⊓ W ≤ W := inf_le_right
  have h₀ : anti (cut j r - cut i l) = 0 := by
    rw [map_sub,← cut_anti,← cut_anti,hr,hl,cut_cut,cut_cut,sub_self]
  obtain ⟨p,q,hp,hq,e⟩ := k _ h₀
  have he : cut j (r - q) = cut i (l - p) := by
    change cut j q - cut i p = cut j r - cut i l at e
    rw [map_sub,map_sub,sub_eq_iff_eq_add.mp e.symm]
    abel
  obtain ⟨z,hz,hz'⟩ := smooth_patch (line A) b c (l - p) (r - q) he
  change cut le_top z = l - p at hz
  change cut le_top z = r - q at hz'
  refine ⟨z,smooth_ext (line A) b c _ _ ?_ ?_⟩
  · change cut (le_top : U ≤ ⊤) (hol v) = cut le_top (hessian z)
    rw [cut_hol,cut_hessian,hz,map_sub,hp,sub_zero,← hl]
    rfl
  change cut (le_top : W ≤ ⊤) (hol v) = cut le_top (hessian z)
  rw [cut_hol,cut_hessian,hz',map_sub,hq,sub_zero,← hr]
  rfl

/-- The converse only needs a smooth splitting of the jump. -/
theorem split_of_potential [T2Space X] [SigmaCompactSpace X] (k : Potential A) :
    KernelSplit A U W := by
  intro s hs
  obtain ⟨l,r,e⟩ := smooth_difference (line A) b c s
  let i : U ⊓ W ≤ U := inf_le_left
  let j : U ⊓ W ≤ W := inf_le_right
  change cut j r - cut i l = s at e
  have h₀ : cut j (anti r) = cut i (anti l) := by
    rw [cut_anti,cut_anti,← sub_eq_zero,← map_sub,e,hs]
  obtain ⟨v,hv,hv'⟩ := smooth_patch (line A) b c (anti l) (anti r) h₀
  change cut le_top v = anti l at hv
  change cut le_top v = anti r at hv'
  have closed : anti v = 0 := by
    apply smooth_ext (line A) b c
    · change cut (le_top : U ≤ ⊤) (anti v) = cut le_top 0
      rw [cut_anti,hv,anti_twice,map_zero]
    change cut (le_top : W ≤ ⊤) (anti v) = cut le_top 0
    rw [cut_anti,hv',anti_twice,map_zero]
  obtain ⟨f,hf⟩ := (potential_iff A).mp k v closed
  refine ⟨l - cut le_top f,r - cut le_top f,?_,?_,?_⟩
  · rw [map_sub,← cut_hessian,← hf,cut_hol,hv]
    exact sub_self _
  · rw [map_sub,← cut_hessian,← hf,cut_hol,hv']
    exact sub_self _
  rw [map_sub,map_sub,cut_cut,cut_cut,sub_sub_sub_cancel_right]
  exact e

theorem two_open_criterion [T2Space X] [SigmaCompactSpace X]
    (hu : Subsingleton (Along.ambient (holoSheaf A) U 1))
    (hw : Subsingleton (Along.ambient (holoSheaf A) W 1)) :
    Potential A ↔ PluriSplit A U W :=
  (Iff.intro (split_of_potential b c) (potential_of_split b c hu hw)).trans (kernel_iff_pluri A U W)

end ANNS.ChapterIII.Kazama.Potentials

