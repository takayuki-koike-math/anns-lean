module

public import ANNSUedaBridge.ClosedSteinHorizontal

/-! # ANNS IV.2.17. One family of equations on every finite layer -/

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

abbrev Generators (J : DefiningIdeal R) {r : ℕ}
    (s : Fin r → Ringed.Sections R.space B) : Prop :=
  ∀ y (hy : y ∈ B), J.atPoint y = generatedAt (R:=R) s hy

theorem gen_cut {r : ℕ} {s : Fin r → Ringed.Sections R.space B}
    (g : Generators J s) (i : A ≤ B) :
    Generators J (fun j => R.space.presheaf.map (homOfLE i).op (s j)) := by
  intro y hy
  rw [g y (i hy)]
  unfold generatedAt
  simp only [germAt_res]

theorem gen_on {r : ℕ} {s : Fin r → Ringed.Sections R.space B}
    (g : Generators J s) (D : DefiningIdeal R) :
    Generators (R:=D.object) (imageIdeal D J) (B:=D.pre B) (fun j => D.restriction B (s j)) := by
  intro y hy
  rw [imageIdeal,extended_stalk,g (D.inclusionMap.val.base y) hy,generatedAt,Ideal.map_span,← Set.range_comp,
    generatedAt]
  congr 1
  exact congrArg Set.range (funext fun j => D.germRestrict_apply y hy (s j))

theorem gen_span {r : ℕ} {s : Fin r → Ringed.Sections R.space B}
    (g : Generators J s) (h : Intrinsic.IsFormal R)
    (hj : LocallyFinitelyGenerated J.asModule) (hs : SteinAt h B n) :
    (onLayer J n).onOpen ((layer R n).pre B) =
      Ideal.span (range fun i => (layer R n).restriction B (s i)) :=
  FormalSpace.OpenTower.span_sections (R:=Intrinsic.stage R n) (B:=(layer R n).pre B)
    (h.finite n) hs (onLayer_coherent h hj n) _ (gen_on g (layer R n))


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
