module

public import ANNS.ChapterIII.DivisorCocycle
public import ANNS.ChapterII.RankDescentEvaluation

/-! # ANNS III.2.65. Products and inverses of Cartier divisors give tensor products and dual line modules -/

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

theorem pic_mul (D E : Divisor R) : pic (D * E) = pic D + pic E := by
  let S (p : Equation D × Equation E) := p.1.domain ⊓ p.2.domain
  have hc : iSup S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := at_point D x
    obtain ⟨j,hj⟩ := at_point E x
    exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩
  exact pic_mul_cover hc (a := fun p ↦ resUnit inf_le_left p.1.funit)
    (b := fun p ↦ resUnit inf_le_right p.2.funit)
    (fun p ↦ p.1.defines.res _) (fun p ↦ p.2.defines.res _)

def picHom (R : LocRingSpC) : Divisor R →* Multiplicative (Pic R.space.toRingedSpace) where
  toFun D := Multiplicative.ofAdd (pic D)
  map_mul' D E := congrArg Multiplicative.ofAdd (pic_mul D E)
  map_one' := by
    have he := pic_mul (1 : Divisor R) 1
    rw [one_mul] at he
    exact congrArg Multiplicative.ofAdd (add_left_cancel (he.symm.trans (add_zero _).symm))

theorem pic_one : pic (1 : Divisor R) = 0 :=
  congrArg Multiplicative.toAdd (map_one (picHom R))

theorem pic_inv (D : Divisor R) : pic D⁻¹ = -pic D :=
  congrArg Multiplicative.toAdd (map_inv (picHom R) D)

theorem tensor_iso (D E : Divisor R) :
    Nonempty (sheaf (D*E) ≅ (Modules.tensor (sheaf E)).obj (sheaf D)) :=
  (class_eq_iff (rank _) (Framing.invertible_tensor (rank D) (rank E))).mp
    ((pic_mul D E).trans (Framing.remark_3_104_tensor _ _).symm)

theorem dual_iso (D : Divisor R) :
    Nonempty (sheaf D⁻¹ ≅ InternalHom.dual (sheaf D)) :=
  (class_eq_iff (rank _) (dual_rank (rank D))).mp
    ((pic_inv D).trans (dual_class _).symm)

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
