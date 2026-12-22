module

public import ANNSUedaBridge.AnalyticNeighborhoodInverse

/-! # ANNS IV.1.7, 9–11. Biholomorphic maps between actual open neighborhoods -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

namespace Rep
variable {f : Rep A B} {g : Rep B A} {U : Opens A.X.space} {V : Opens B.X.space}

def LeftOn.shrunk (h : f.LeftOn g U) (V : Opens B.X.space) :
    A.X.restrict (U ⊓ f.before V) ⟶ B.X.restrict (V ⊓ g.before U) :=
  into _ (h.into_other (V:=V) (A.X.inclusion (U ⊓ f.before V)) (inside_inclusion le_rfl))

theorem LeftOn.shrunk_comp (h : f.LeftOn g U) (V : Opens B.X.space) :
    h.shrunk V ≫ B.X.inclusion (V ⊓ g.before U) =
      f.acts (A.X.inclusion (U ⊓ f.before V)) (inside_inclusion (inf_le_left.trans h.le)) :=
  into_comp _ _

theorem LeftOn.shrunk_respects (h : f.LeftOn g U) (V : Opens B.X.space) :
    Respects A.I B.I (A.X.inclusion (U ⊓ f.before V))
      (h.shrunk V ≫ B.X.inclusion (V ⊓ g.before U)) := by
  rw [shrunk_comp]
  exact f.respects_acts _ _

theorem LeftOn.shrunk_inverse (h : f.LeftOn g U) (k : g.LeftOn f V) :
    h.shrunk V ≫ k.shrunk U = 𝟙 _ := by
  let := OpenLift.mono (A.X.inclusion (U ⊓ f.before V))
  apply (cancel_mono (A.X.inclusion (U ⊓ f.before V))).mp
  rw [Category.assoc,k.shrunk_comp,← acts_pre,Category.id_comp]
  let i := A.X.inclusion (U ⊓ f.before V)
  have t : Inside i U := inside_inclusion inf_le_left
  have l := h.shrunk_comp V
  have a := f.acts_inside (V:=g.dom) (t.smaller h.domain)
  exact (g.acts_congr _ a l).trans (h.inverse i t _ a)

/-- The two shrinkings correspond exactly under the representatives. -/
def LeftOn.iso (h : f.LeftOn g U) (k : g.LeftOn f V) :
    A.X.restrict (U ⊓ f.before V) ≅ B.X.restrict (V ⊓ g.before U) where
  hom := h.shrunk V
  inv := k.shrunk U
  hom_inv_id := h.shrunk_inverse k
  inv_hom_id := k.shrunk_inverse h

end Rep

end ANM
end
end ANNS.ChapterIV