module

public import ANNS.ChapterIII.PicardConstants

/-! # ANNS III.2.137. The holomorphic exponential sequence (192) on arbitrary complex spaces -/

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

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open Potentials.FlatLines (hol UnitSec toUnit ScalarGerms scalar_section scalar_ext)
set_option synthInstance.maxHeartbeats 260000

theorem exp_integers (h : IsComplexSpace R) (c : Constants R ℤ U) :
    exp h (constantsOn R (Int.castAddHom ℂ) U c) = 1 := by
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro p hp
  change germAt R hp _ = germAt R hp (1 : Sections R.space U)
  rw [map_one]
  exact (on_exp h _ ⟨p,hp⟩).kernel.mpr ⟨c.val ⟨p,hp⟩,constants_germ R _ c ⟨p,hp⟩⟩

theorem integers_injective (R : LocRingSpC) (U : Opens R.space) :
    Injective (constantsOn R (Int.castAddHom ℂ) U) := by
  intro a b hab
  apply Subtype.ext
  funext p
  apply Int.cast_injective (α:=ℂ)
  exact (constants_value R _ a p).symm.trans
    ((congrArg (R.value p) hab).trans (constants_value R _ b p))

theorem exp_kernel (h : IsComplexSpace R) (s : Sections R.space U) (hs : exp h s = 1) :
    ∃ c : Constants R ℤ U,constantsOn R (Int.castAddHom ℂ) U c = s := by
  have hi (p : U) : ∃ a : ℤ,germAt R p.property s = scalar R p.val a := by
    apply (on_exp h s p).kernel.mp
    rw [hs,map_one]
  choose c hc using hi
  have hv : ((↑) : ℤ → ℂ) ∘ c = fun p : U => R.value p s := by
    funext p
    exact (scalar_value R p.val (c p)).symm.trans (congrArg (R.germValue p.val) (hc p).symm)
  have hcont : Continuous c := Complex.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
    (hv.symm ▸ ReducedFunctions.continuous_value h s)
  let z : Constants R ℤ U := ⟨c,fun _ => (isOpen_discrete _).preimage hcont⟩
  refine ⟨z,?_⟩
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro p hp
  exact (constants_germ R (Int.castAddHom ℂ) z ⟨p,hp⟩).trans (hc ⟨p,hp⟩).symm

def sequence (h : IsComplexSpace R) : ShortComplex (AbSheaf R.space.toTopCat) :=
  ShortComplex.mk (integers R) (exponential h) (by
    ext U c
    exact Additive.toMul.injective (Units.ext (exp_integers h (U:=U.unop) c)))

theorem formula_192 (h : IsComplexSpace R) : (sequence h).ShortExact := by
  have e := Transition.exact_of_sections (sequence h)
    (fun U => integers_injective R U.unop) (fun U y hy =>
      exp_kernel h (U:=U.unop) y (congrArg (fun v : UnitSec R U.unop => (toUnit R v).val) hy))
  exact ShortComplex.ShortExact.mk' e.1 e.2 (exponential_epi h)

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
