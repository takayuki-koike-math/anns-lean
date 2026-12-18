module

public import ANNS.ChapterIII.DivisorTransition

/-! # ANNS III.2.65. Picard class calculated from a prescribed cover of local equations -/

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

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open RankDescent
open ANNS.ChapterII.Ringed.Descent.Frame (sec resM resR)

open Descent OrderedCech OrderedCech.Comparison

variable {ι : Type} {S : ι → Opens R.space} {a b : ∀ i, (M R (S i))ˣ}

def pic (D : Divisor R) : Pic R.space.toRingedSpace := lineClass (sheaf D) (rank D)

def coverFrames (hc : iSup S = ⊤) (ha : ∀ i, Defines D (a i)) : Frames (sheaf D) 1 :=
  ⟨ι,S,hc,fun i ↦ chart (ha i)⟩

def cochain (ha : ∀ i, Defines D (a i)) : Comparison.A (units R.space.toRingedSpace) S 1 :=
  fun t ↦ Additive.ofMul (Eqn.change (ha (t 0)) (ha (t 1))
    (W := meet S t) (fun _ hx ↦ hx 0) (fun _ hx ↦ hx 1))

theorem closed (hc : iSup S = ⊤) (ha : ∀ i, Defines D (a i)) :
    d _ S 1 (cochain ha) = 0 := (coverFrames hc ha).line.closed

theorem pic_cech (hc : iSup S = ⊤) (ha : ∀ i, Defines D (a i)) :
    remark_3_104 R.space.toRingedSpace (pic D) =
      leg (units R.space.toRingedSpace).obj 1 hc (Comparison.cl (cochain ha) (closed hc ha)) :=
  remark_3_104_apply _ (coverFrames hc ha).line

theorem defines_mul (hf : Defines D f) (hg : Defines E g) : Defines (D * E) (f * g) := by
  rw [Defines,map_mul,map_mul,hf,hg]

theorem change_mul {p q : (M R V)ˣ} (hf : Defines D f) (hp : Defines D p)
    (hg : Defines E g) (hq : Defines E q) (i : W ≤ U) (j : W ≤ V) :
    Eqn.change (defines_mul hf hg) (defines_mul hp hq) i j =
      Eqn.change hf hp i j * Eqn.change hg hq i j := by
  apply holUnits_injective R W
  rw [Eqn.ratio,map_mul (holUnits R W),Eqn.ratio,Eqn.ratio,map_mul,map_mul,div_mul_div_comm]

theorem cochain_mul (ha : ∀ i, Defines D (a i)) (hb : ∀ i, Defines E (b i)) :
    cochain (fun i ↦ defines_mul (ha i) (hb i)) = cochain ha + cochain hb := by
  funext t
  rw [cochain,change_mul]
  rfl

theorem pic_mul_cover (hc : iSup S = ⊤) (ha : ∀ i, Defines D (a i))
    (hb : ∀ i, Defines E (b i)) : pic (D*E) = pic D + pic E := by
  apply (remark_3_104 R.space.toRingedSpace).injective
  rw [map_add,pic_cech hc ha,pic_cech hc hb,
    pic_cech hc (fun i ↦ defines_mul (ha i) (hb i)),← map_add,← Comparison.cl_add]
  exact congrArg _ (by congr 1;exact cochain_mul ha hb)

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
