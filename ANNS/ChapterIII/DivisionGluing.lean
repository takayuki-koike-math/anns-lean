module

public import ANNS.ChapterIII.LocalDivision

/-! # ANNS III.2.60. Gluing local quotients by a regular section -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace LocalEquation

open AnalyticGeometry.Codimension

def Regular (R : LocRingSpC) {U : Opens R.space} (f : Sections R.space U) : Prop :=
  ∀ p : U, germAt R p.property f ∈ nonZeroDivisors (LocalRing R p.val)

theorem Regular.cut_section {f : Sections R.space U} (hf : Regular R f) (i : V ≤ U) :
    Regular R (cut i f) := by
  intro p
  rw [germ_cut]
  exact hf ⟨p.val,i p.property⟩

theorem Regular.cancel {f a b : Sections R.space U} (hf : Regular R f)
    (he : f * a = f * b) : a = b := by
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro y hy
  have h := congrArg (germAt R hy) he
  rw [map_mul,map_mul] at h
  change germAt R hy a = germAt R hy b
  apply sub_eq_zero.mp
  exact (mem_nonZeroDivisors_iff.mp (hf ⟨y,hy⟩)).1 _ (by rw [mul_sub,h,sub_self])

theorem Regular.quotient {f g : Sections R.space U} (hf : Regular R f)
    (hd : ∀ p : U, germAt R p.property f ∣ germAt R p.property g) :
    ∃! b, g = f * b := by
  have hg (p : U) : ∃ (W : Opens R.space) (i : W ≤ U), p.val ∈ W ∧
      ∃ b, cut i g = cut i f * b := by
    obtain ⟨W,i,_,hp,he⟩ := local_division p.property p.property (hd p)
    exact ⟨W,i,hp,he⟩
  choose W i hW b hb using hg
  have he : iSup W = U := le_antisymm (iSup_le i) fun x hx ↦
    Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hW _⟩
  have eq (p : U) {V : Opens R.space} (k : V ≤ W p) :
      cut (k.trans (i p)) g = cut (k.trans (i p)) f * cut k (b p) := by
    have ht := congrArg (cut k) (hb p)
    rwa [map_mul,cut_cut,cut_cut] at ht
  have hc : TopCat.Presheaf.IsCompatible R.space.presheaf W b := by
    intro p q
    let V := W p ⊓ W q
    apply (hf.cut_section (show V ≤ U from inf_le_left.trans (i p))).cancel
    exact (eq p (V := V) inf_le_left).symm.trans (eq q (V := V) inf_le_right)
  obtain ⟨c,hc,_⟩ := R.space.sheaf.existsUnique_gluing W b hc
  have main : g = f * cut he.ge c := by
    apply TopCat.Presheaf.section_ext R.space.sheaf U
    intro x hx
    let p : U := ⟨x,hx⟩
    have e : cut (i p) g = cut (i p) (f * cut he.ge c) := by
      rw [map_mul,cut_cut,hb p]
      exact congrArg (cut (i p) f * ·) (hc p).symm
    have eh := congrArg (germAt R (hW p)) e
    rw [germ_cut,germ_cut] at eh
    exact eh
  exact ⟨cut he.ge c,main,fun a ha ↦ hf.cancel (ha.symm.trans main)⟩

end LocalEquation

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
