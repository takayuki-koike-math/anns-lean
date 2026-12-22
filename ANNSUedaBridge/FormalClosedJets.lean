module

public import ANNSUedaBridge.FormalClosedSections
public import ANNSUedaBridge.FormalSpaceProjection

/-! # ANNS IV.2.17. Finite projections detect sections, also after restriction -/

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

open Tower

variable (D) {W B : Opens R.space}

abbrev formal (D : DefiningIdeal R) (B : Opens R.space) := Model.Sec D (D.pre B)

abbrev jet (D : DefiningIdeal R) (n : ℕ) (B : Opens R.space) :
    formal D B →+* (thick D n).ring ((thick D n).pre B) :=
  FormalSpace.project D n (D.pre B)

theorem jet_analytic (B : Opens R.space) (n : ℕ) (s : Ringed.Sections R.space B) :
    jet D n B (Model.restrictAnalytic D D.support B s) = (thick D n).restriction B s :=
  FormalSpace.project_analytic D n B s

theorem jet_eq_iff (n : ℕ) (s t : formal D B) :
    jet D n B s = jet D n B t ↔
      ∀ p : D.pre B, level _ n (s.val p) = level _ n (t.val p) := by
  change quotientSections D n _ (FormalSpace.cut D n _ s) =
    quotientSections D n _ (FormalSpace.cut D n _ t) ↔ _
  rw [(quotientSections D n _).injective.eq_iff]
  constructor
  · intro e p
    let q : (thick D n).base := ⟨p.val.val,(thick_support D n).ge p.val.property⟩
    exact congrFun (congrArg Subtype.val e) ⟨q,p.property⟩
  intro e
  exact Subtype.ext (funext fun q => e ⟨FormalSpace.center D n q.val,q.property⟩)

theorem jet_lower (d : m ≤ n) {s t : formal D B} (e : jet D n B s = jet D n B t) :
    jet D m B s = jet D m B t := by
  apply (jet_eq_iff D _ s t).mpr
  intro p
  rw [← compat (s.val p) d,← compat (t.val p) d,(jet_eq_iff D n s t).mp e p]

theorem jet_ext {s t : formal D B} (e : ∀ n, jet D n B s = jet D n B t) : s = t :=
  Subtype.ext (funext fun p => Tower.ext (fun n => (jet_eq_iff D n s t).mp (e n) p))

abbrev cut (i : W ≤ B) : formal D B →+* formal D W :=
  Model.restrict D (Model.onCenterMap D.support (homOfLE i))

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
