module

public import ANNS.ChapterIII.DivisorPullGroup
public import ANNS.ChapterIII.CartierDominance

/-! # ANNS III.2.70. Total transform for maps preserving regular germs -/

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

def Full (φ : T ⟶ R) : Prop := ∀ y : T.space, Preserves (sharp φ y)

theorem Full.all (a : Full φ) (D : Divisor R) : CanPull φ D :=
  fun y ↦ (a y).carries _

def total (h : IsComplexSpace R) (k : IsComplexSpace T) (a : Full φ) :
    Divisor R →* Divisor T where
  toFun D := pull h k (a.all D)
  map_one' := (isPull h k (a.all 1)).unique (IsPull.one φ)
  map_mul' D E := (isPull h k _).unique ((isPull h k (a.all D)).mul (isPull h k (a.all E)))

theorem isTotal (h : IsComplexSpace R) (k : IsComplexSpace T) (a : Full φ) (D : Divisor R) :
    IsPull φ D (total h k a D) := isPull h k (a.all D)

variable {S : LocRingSpC} {ψ : S ⟶ T} {J : Divisor S}

theorem sharp_comp (ψ : S ⟶ T) (φ : T ⟶ R) (p : S.space) :
    sharp (ψ ≫ φ) p = (sharp ψ p).comp (sharp φ (ψ.val.base p)) := by
  unfold sharp
  rw [LocRingSpC.comp_stalk]
  rfl

theorem Full.comp (b : Full ψ) (a : Full φ) : Full (ψ ≫ φ) := by
  intro p
  rw [sharp_comp]
  exact (b p).comp (a _)

theorem IsPull.comp (b : IsPull ψ F J) (a : IsPull φ D F) (h : Full ψ) :
    IsPull (ψ ≫ φ) D J := by
  intro p
  rw [sharp_comp]
  exact (b p).comp (a _) (h p)

theorem total_comp (h : IsComplexSpace R) (k : IsComplexSpace T) (l : IsComplexSpace S)
    (a : Full φ) (b : Full ψ) :
    total h l (b.comp a) = (total k l b).comp (total h k a) := by
  apply MonoidHom.ext
  intro D
  exact (isTotal h l _ _).unique ((isTotal k l b _).comp (isTotal h k a D) b)

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
