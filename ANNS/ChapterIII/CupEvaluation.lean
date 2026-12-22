module

public import ANNS.ChapterIII.CupPeriods
public import ANNS.ChapterI.IntegralSimplicialCochainDifferential

/-! # ANNS III.2, (202)–(203). Integration against a cycle of the integral chain complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Function
open scoped Simplicial BigOperators Classical
namespace ANNS.ChapterIII.IntersectionCup

open ANNS.Integral.SimplicialCochains

variable {n m p q r : ℕ}

universe u v
variable {X Y : SSet.{u}} {F : Type v} [Ring F]

open ANNS.Integral.NonnegativeCohomology (cycles boundary boundaries classOf)


abbrev Chain (X : SSet.{u}) (n : ℕ) := (integerComplex X).X n

def NoBoundary (c : Chain X n) : Prop :=
  ∀ m,n = m+1 → ((integerComplex X).d n m).hom c = 0

def valueAt (F : Type v) [Ring F] (c : Chain X n) : Cochain X F n →ₗ[ℤ] F :=
  (LinearMap.applyₗ c).comp (functionEquiv X F n).symm.toLinearMap

theorem valueAt_boundary (c : Chain X (n+1)) (h : NoBoundary c) (v : Cochain X F n) :
    valueAt F c (differential X F n v) = 0 := by
  obtain ⟨f,rfl⟩ := (functionEquiv X F n).surjective v
  rw [← functionEquiv_differential]
  change (functionEquiv X F (n+1)).symm (functionEquiv X F _ _) c = 0
  rw [LinearEquiv.symm_apply_apply]
  change f (((integerComplex X).d (n+1) n).hom c) = 0
  rw [h n rfl,map_zero]

def evaluate (F : Type v) [Ring F] (c : Chain X n) (h : NoBoundary c) :
    Cohomology X F n →ₗ[ℤ] F :=
  (B X F n).liftQ ((valueAt F c).comp (Z X F n).subtype) (by
    intro z hz
    cases n with
    | zero =>
      have hz' : z = 0 := (Submodule.mem_bot ℤ).mp hz
      exact LinearMap.mem_ker.mpr (hz' ▸ map_zero _)
    | succ n =>
      obtain ⟨v,rfl⟩ := hz
      exact valueAt_boundary c h v)

theorem evaluate_proj (c : Chain X n) (h : NoBoundary c) (z : Z X F n) :
    evaluate F c h (proj X F n z) = valueAt F c z.val := rfl

theorem value_cast (F : Type v) [Ring F] (c : Chain X n) (v : Cochain X ℤ n) :
    valueAt F c (coefficientMap X (additive (Int.castRingHom F)) n v) =
      (valueAt ℤ c v : F) := by
  have e : (functionEquiv X F n).symm (coefficientMap X (additive (Int.castRingHom F)) n v)
      = (additive (Int.castRingHom F)).comp ((functionEquiv X ℤ n).symm v) := by
    apply functional_ext
    intro s
    rw [LinearMap.comp_apply,functionEquiv_symm_generator,functionEquiv_symm_generator]
    rfl
  exact DFunLike.congr_fun e c

theorem Lifts.eval {z : Z X ℤ n} {w : Cochain X F n} (hw : Lifts z w)
    (c : Chain X n) (h : NoBoundary c) :
    valueAt F c w = (evaluate ℤ c h (proj X ℤ n z) : F) := by
  obtain ⟨y,rfl,hy⟩ := hw
  rw [← evaluate_proj c h,hy]
  exact value_cast F c z.val

end ANNS.ChapterIII.IntersectionCup
