module

public import ANNS.ChapterIII.RelativeLink

/-! # ANNS III.2.71–72. Extending the initial segments with no additional stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {M N : LocRingSpC} {φ : L ⟶ T} {ψ : C ⟶ T}
namespace Ambient

variable (H : Ambient i W) (t : Tower ρ (i.val.base ⁻¹' W))
    [LocallyRingedSpace.IsOpenImmersion i.val]

def advance (n : ℕ) (E : Extension i (t.initial n) W) :
    Link E (t.initial (n+1)) (t.edge n) :=
  (link_exists E H.regular (t.next n).symm (t.stage n)).some

def level (n : ℕ) : Extension i (t.initial n) W :=
  Nat.rec (motive := fun k => Extension i (t.initial k) W)
    (H.start t.start) (fun k e => (H.advance t k e).top) n

def edge (n : ℕ) : (H.level t (n+1)).total ⟶ (H.level t n).total :=
  (H.advance t n (H.level t n)).arrow

theorem first : Over (H.level t 0).proj ∅ := identity_over H.space H.reduced

theorem next (n : ℕ) :
    H.edge t n ≫ (H.level t n).proj = (H.level t (n+1)).proj :=
  (H.advance t n (H.level t n)).comp

theorem stage (n : ℕ) : Edge (H.edge t n) ((H.level t n).proj.val.base ⁻¹' W) :=
  (H.advance t n (H.level t n)).stage

theorem edge_patch (n : ℕ) :
    (H.level t (n+1)).patch.lift ≫ H.edge t n =
      t.edge n ≫ (H.level t n).patch.lift :=
  (H.advance t n (H.level t n)).local_eq

def limitSpace : Extension i ρ W :=
  H.total (t.modification (analytic_preimage H.analytic i) (dense_open i H.dense))

def tail (n : ℕ) : (H.limitSpace t).total ⟶ (H.level t n).total :=
  (H.limitSpace t).map (H.level t n) (t.tail n) (t.factor n).symm

theorem factor (n : ℕ) : H.tail t n ≫ (H.level t n).proj = (H.limitSpace t).proj :=
  (H.limitSpace t).map_proj _ _ (t.factor n).symm

theorem tail_patch (n : ℕ) : (H.limitSpace t).patch.lift ≫ H.tail t n =
    t.tail n ≫ (H.level t n).patch.lift :=
  (H.limitSpace t).map_patch _ _ (t.factor n).symm

theorem compatible (n : ℕ) : H.tail t n = H.tail t (n+1) ≫ H.edge t n := by
  refine (H.limitSpace t).ext_map (H.level t n) (H.factor t n) ?_ ?_
  · rw [Category.assoc,H.next,H.factor]
  · rw [H.tail_patch,← Category.assoc,H.tail_patch,Category.assoc,H.edge_patch,
      t.compatible n,Category.assoc]

end Ambient

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
