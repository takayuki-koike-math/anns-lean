module

public import ANNSUedaBridge.FormalClosedQuotient
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-! # ANNS IV.2.17. The precise module completeness input and its effect on sections -/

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

open CategoryTheory.Limits
namespace Adic

/-- The cone under consideration in the forward implication of IV.2.16(i). -/
def cone (D : DefiningIdeal R) (M : Sh R) : Cone (Powers.stages D M) where
  pt := M
  π := {
    app n := Powers.proj D M n.unop
    naturality := by
      intro n m d
      change 𝟙 M ≫ Powers.proj D M m.unop =
        Powers.proj D M n.unop ≫ Powers.down D M d.unop.le
      rw [Category.id_comp,Powers.proj_down] }

/-- Completeness always refers to the natural projections. -/
def Complete (D : DefiningIdeal R) (M : Sh R) := Nonempty (IsLimit (cone D M))

def compare (D : DefiningIdeal R) (M : Sh R) : M ⟶ limit (Powers.stages D M) :=
  limit.lift _ (cone D M)

theorem compare_proj (D : DefiningIdeal R) (M : Sh R) (n : ℕ) :
    compare D M ≫ limit.π (Powers.stages D M) (op n) = Powers.proj D M n :=
  limit.lift_π _ _

theorem complete_iff (D : DefiningIdeal R) (M : Sh R) :
    Complete D M ↔ IsIso (compare D M) := by
  constructor
  · rintro ⟨l⟩
    exact (l.conePointUniqueUpToIso (limit.isLimit _)).isIso_hom
  intro h
  have : IsIso ((limit.isLimit (Powers.stages D M)).lift (cone D M)) := h
  exact ⟨(limit.isLimit _).ofPointIso⟩

abbrev sections (R : LocRingSpC) (B : Opens R.space) : Sh R ⥤ Type :=
  SheafOfModules.evaluation (ComplexGeometry.structureSheaf R) (op B) ⋙ forget _

theorem Complete.onOpen (h : Complete D M) (B : Opens R.space)
    (s : ∀ n, Coherence.Sec (Powers.quotient D M n) B)
    (hs : ∀ {m n} (d : m ≤ n), (Powers.down D M d).val.app (op B) (s n) = s m) :
    ∃! t : Coherence.Sec M B, ∀ n, (Powers.proj D M n).val.app (op B) t = s n := by
  obtain ⟨l⟩ := h
  have a := isLimitOfPreserves (sections R B) l
  have b := (Types.isLimit_iff _).mp ⟨a⟩ (fun i => s i.unop) (fun d => hs d.unop.le)
  obtain ⟨t,k,u⟩ := b
  exact ⟨t,fun n => k (op n),fun y e => u y (fun n => e n.unop)⟩

end Adic

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
