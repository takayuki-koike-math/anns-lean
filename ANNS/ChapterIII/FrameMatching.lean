module

public import ANNS.ChapterIII.DivisorPullExistence
public import ANNS.ChapterII.RingedClassification

/-! # ANNS III.2.70. Gluing the identity in matching rank-one frames over a refinement -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

namespace FrameMatching

open Descent Descent.Frame Descent.Framing

variable {X : RingedSpace.{0}} {A B : Modules.Mod X} {ι : Type}
    {P Q : ι → Opens X} (i : ∀ u, P u ≤ Q u)
    (a : ∀ u, Frame A (Q u)) (b : ∀ u, Frame B (P u))

def Match : Prop := ∀ u v (S : Opens X) (h : S ≤ P u) (k : S ≤ P v),
  coeff (a u) (a v) (h.trans (i u)) (k.trans (i v)) = coeff (b u) (b v) h k

def localMap (H : Match i a b) : LocalMap A B P where
  map u _ h := (vec (b u) h).comp (val (a u) (h.trans (i u)))
  natural := by
    intro u D S h k x
    change resM k (vec (b u) h (val _ _ x)) = vec (b u) _ (val (a u) _ (resM k x))
    rw [← vec_res,val_res]
  agree := by
    intro u v S h k x
    apply (coord (b u) h).injective
    change val (b u) h (vec (b u) _ (val (a u) _ x)) =
      val (b u) h (vec (b v) _ (val (a v) _ x))
    rw [val_change (b u) (b v) h k (vec (b v) _ _),val_vec,val_vec,
      val_change (a u) (a v) _ (k.trans (i v)) x,H]

def iso (hp : iSup P = ⊤) (H : Match i a b) : A ≅ B :=
  (localMap i a b H).iso hp (fun u _ h ↦
    ((coord (a u) (h.trans (i u))).trans (coord (b u) h).symm).bijective)

theorem formula (hp : iSup P = ⊤) (H : Match i a b) {S D : Opens X}
    (x : sec A S) (u : ι) (l : D ≤ S) (h : D ≤ P u) :
    val (b u) h (resM l ((iso i a b hp H).hom.val.app (op S) x)) =
      val (a u) (h.trans (i u)) (resM l x) := by
  change val _ _ (resM l ((localMap i a b H).app hp x)) = _
  rw [LocalMap.formula _ _ _ u _ h]
  exact val_vec _ _ _

end FrameMatching

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
