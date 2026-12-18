module

public import ANNS.ChapterIII.DivisorPullObstruction
public import ANNS.ChapterIII.PullDivisorCanonical

/-! # ANNS III.2.70. The inverse-image line remains invertible even when its canonical section becomes zero -/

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

open Twist RankDescent Descent.Frame

theorem equation_value (φ : T ⟶ R) (hD : Effective D) {s : Sections R.space U}
    (hs : Regular R s) (hd : Defines D (liftUnit hs)) :
    val (preFrame φ hd) le_rfl (resM le_top (pullGlobal φ (canonical hD))) =
      φ.val.c.app (op U) s := by
  have he := FramePullback.triv_coord (ringed φ) (chart hd) le_rfl
    (resM (le_top : U ≤ ⊤) (M := Twist.sheaf D) (canonical hD)) 0
  rw [PullbackStalk.pullSection_res] at he
  have hc : coord hd (cutO D le_top (canonical hD)) = s :=
    incl_injective R U (canonical_coordinate hD hd)
  exact he.trans (congrArg (FramePullback.ringMap (ringed φ) U) hc)

theorem pull_zero (hD : Effective D) (hf : (ideal hD).Vanishes φ) :
    pullGlobal φ (canonical hD) = 0 := by
  have e := hD
  choose U hu s hs hd using e
  have cov : iSup (fun x ↦ pre φ (U x)) = ⊤ :=
    top_unique fun p _ ↦ Opens.mem_iSup.mpr ⟨φ.val.base p,hu _⟩
  apply TopCat.Sheaf.eq_of_locally_eq'
    ((SheafOfModules.toSheaf.{0} (Modules.ring T.space.toRingedSpace)).obj (inverseLine φ D))
    (fun x ↦ pre φ (U x)) ⊤ (fun _ ↦ homOfLE le_top) (le_of_eq cov.symm)
  intro x
  have hz : s x ∈ (ideal hD).onOpen (U x) := by
    apply (DefiningIdeal.onOpen_iff _ _).mpr
    intro p
    rw [ideal_equation hD (hs x) (hd x) p]
    exact Ideal.subset_span rfl
  apply (Descent.Framing.coord (preFrame φ (hd x)) le_rfl).injective
  have h0 : resM (M := inverseLine φ D) (le_top : pre φ (U x) ≤ ⊤) 0 = 0 :=
    map_zero ((inverseLine φ D).val.map (homOfLE (le_top : pre φ (U x) ≤ ⊤)).op).hom
  exact (equation_value φ hD (hs x) (hd x)).trans
    ((hf _ _ hz).trans ((map_zero (val (preFrame φ (hd x)) le_rfl)).symm.trans
      (congrArg (val (preFrame φ (hd x)) le_rfl) h0.symm)))

theorem own_support (hD : Effective D) (p : (ideal hD).base) :
    ¬ CanPull (ideal hD).inclusionMap D ∧
    Modules.Invertible (inverseLine (ideal hD).inclusionMap D) ∧
    pullGlobal (ideal hD).inclusionMap (canonical hD) = 0 :=
  ⟨cannot_pull_inclusion hD p,inverse_rank _ _,
    pull_zero hD (fun _ t ht ↦ ((ideal hD).kernel_iff t).mpr ht)⟩

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
