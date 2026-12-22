module

public import ANNSUedaBridge.ClosedSteinRepresent

/-! # ANNS IV.2.17. Reading the finite components via a commutative square -/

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

theorem lift_square_sequence (X Y : ℕ → Sh R) (B : Opens R.space)
    (f : M ⟶ N) (g : ∀ n, X n ⟶ Y n) (i : ∀ n, M ⟶ X n) (j : ∀ n, N ⟶ Y n)
    (e : ∀ n, i n ≫ g n = f ≫ j n)
    (Z : Type) (view : Coherence.Sec N B → Z) (read : ∀ n, Z → Coherence.Sec (Y n) B)
    (comp : ∀ n s, read n (view s) = (j n).val.app (op B) s)
    (ext : ∀ {s t}, (∀ n, read n s = read n t) → s = t)
    (t : Z) (a : ∀ n, Coherence.Sec (X n) B)
    (ha : ∀ n, (g n).val.app (op B) (a n) = read n t)
    (h : ∃ w, ∀ n, (i n).val.app (op B) w = a n) :
    ∃ w, view (f.val.app (op B) w) = t := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,ext (fun n => ?_)⟩
  rw [comp,← app_square f (g n) (i n) (j n) (e n),hw,ha]

theorem lift_of_compatible (h : Intrinsic.IsFormal R) (t : Full J B)
    (a : ∀ n, sectionAt R n B)
    (ha : ∀ n, (horizontal J n).val.app (op B) (a n) = component J n B t)
    (k : ∀ {m n} (d : m ≤ n), (vertical R d).val.app (op B) (a n) = a m) :
    ∃ f : Coherence.Sec (scalars R) B, expand J B ((project J).val.app (op B) f) = t :=
  lift_square_sequence (M:=scalars R) (N:=closedModule J)
    (layers R) (quotient J) B (project J) (horizontal J) (fun n => project (layer R n))
    (reduce J) (horizontal_eq J) (Full J B) (expand J B) (fun n => component J n B)
    (fun n => component_expand J n B) (fun {_ _} e => component_ext J (B:=B) e)
    t a ha (represent_sequence (B:=B) h a k)


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
