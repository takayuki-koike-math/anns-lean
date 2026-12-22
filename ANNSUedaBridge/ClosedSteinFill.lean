module

public import ANNSUedaBridge.ClosedSteinCorrection

/-! # ANNS IV.2.17. Correction in a commutative square of sections -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem app_square {P Q : Sh R} (f : M ⟶ N) (g : P ⟶ Q) (i : M ⟶ P)
    (j : N ⟶ Q) (e : i ≫ g = f ≫ j) (B : Opens R.space) (v : Coherence.Sec M B) :
    g.val.app (op B) (i.val.app (op B) v) = j.val.app (op B) (f.val.app (op B) v) :=
  apply_comp i g _ e B v

theorem fill_square {X Y P Q : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup P] [AddCommGroup Q] (f : X →+ Y) (g : P →+ Q) (i : X →+ P) (j : Y →+ Q)
    (eq : ∀ b, g (i b) = j (f b)) (hf : Surjective f)
    (hk : ∀ a, g a = 0 → ∃ c, f c = 0 ∧ i c = a)
    (y : Y) (z : P) (hy : g z = j y) :
    ∃ b, f b = y ∧ i b = z := by
  obtain ⟨b,hb⟩ := hf y
  obtain ⟨c,hc,hc'⟩ := hk (i b - z) (by rw [map_sub,eq,hb,hy,sub_self])
  exact ⟨b - c,by rw [map_sub,hb,hc,sub_zero],by rw [map_sub,hc',sub_sub_cancel]⟩

theorem fill_sections {P Q : Sh R} (f : M ⟶ N) (g : P ⟶ Q) (i : M ⟶ P)
    (j : N ⟶ Q) (e : i ≫ g = f ≫ j) (B : Opens R.space)
    (hf : Surjective (f.val.app (op B)))
    (hk : ∀ a, g.val.app (op B) a = 0 → ∃ c,
      f.val.app (op B) c = 0 ∧ i.val.app (op B) c = a)
    (y : Coherence.Sec N B) (z : Coherence.Sec P B)
    (hy : g.val.app (op B) z = j.val.app (op B) y) :
    ∃ b, f.val.app (op B) b = y ∧ i.val.app (op B) b = z :=
  fill_square (f.val.app (op B)).hom.toAddMonoidHom (g.val.app (op B)).hom.toAddMonoidHom
    (i.val.app (op B)).hom.toAddMonoidHom (j.val.app (op B)).hom.toAddMonoidHom
    (app_square f g i j e B) hf hk y z hy


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
