module

public import ANNSUedaBridge.FormalColimitRinged

/-! # ANNS IV.2.25. Joint injectivity on opens and compatibility with constants -/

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

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Colimit

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J : DefiningIdeal R}
    {m n : ℕ}

theorem project_injective (J : DefiningIdeal R) {U : Opens J.base} {a b : Model.Sec J U}
    (h : ∀ n, project J n U a = project J n U b) : a = b := by
  apply Subtype.ext
  funext p
  apply Tower.ext
  intro n
  have e := (quotientSections J n _).injective (h n)
  exact congrArg (fun v : JetStage.Sec J n (centerPre J n U) =>
    v.val ⟨centerPoint J n p.val,p.property⟩) e

variable (s : Cocone (spaces J))

theorem sections_top (n : ℕ) (t : Sections s.pt.space ⊤) :
    project J n ⊤ (sections s ⊤ t) = (leg s n).val.c.app (op ⊤) t := by
  have e : cut J n ⊤ (sections s ⊤ t) = readLeg s n t := by
    apply Subtype.ext
    funext p
    exact point_germ s n (p:=center J n p.val) (U:=⊤) (by trivial) t
  exact (congrArg (quotientSections J n _) e).trans
    ((quotientSections J n _).apply_symm_apply _)

theorem sections_scalar (z : ℂ) :
    sections s ⊤ (s.pt.scalar z) = (object J).scalar z := by
  apply project_injective J
  intro n
  exact (sections_top s n _).trans
    (((leg s n).property z).trans ((projectMap J n).property z).symm)

/-- The induced morphism is local at all points and preserves complex scalars. -/
def desc : object J ⟶ s.pt := ⟨localMap s,sections_scalar s⟩

theorem desc_base (p : J.base) : (desc s).val.base p = baseMap s p := rfl

theorem desc_app (U : Opens s.pt.space) (t : Sections s.pt.space U) :
    (desc s).val.c.app (op U) t = sections s U t := rfl

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
