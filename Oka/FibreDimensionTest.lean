module

public import Oka.FibreDimensionRestricted

/-! Testing positive fibre dimension along a closed analytic set on which the map is proper and injective. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

def ProperInjective (f : X ⟶ Y) (P : ClosedIdeal X) : Prop :=
  IsProperMap (fun t : P.locus => f.base t.val) ∧ Set.InjOn f.base P.locus

theorem ProperInjective.restrict (a : ProperInjective f P) (n : ℕ) :
    IsProperMap (restriction P f n).base ∧ Function.Injective (restriction P f n).base := by
  change IsProperMap (fun t : (neighbourhood P n).locus => f.base t.val) ∧
    Function.Injective (fun t : (neighbourhood P n).locus => f.base t.val)
  rw [neighbourhood_locus]
  exact ⟨a.1,fun _ _ h => Subtype.ext (a.2 (Subtype.property _) (Subtype.property _) h)⟩

theorem ProperInjective.colength (a : ProperInjective f P) (h : x ∈ P.locus) (n : ℕ) :
    Colength (X.scalarAt x) (step P (closedFibre f (f.base x)) x n)
      (lengthAt P f n (f.base x)) :=
  step_length h (a.restrict n).1 (a.restrict n).2

theorem ProperInjective.test (a : ProperInjective f P) (h : x ∈ P.locus) :
    (¬ (∀ᶠ z in 𝓝 x, f.base z = f.base x → z = x)) ↔
      ∀ n, n ≤ lengthAt P f n (f.base x) := by
  let Q := closedFibre f (f.base x)
  have e : (∀ᶠ z in 𝓝 x, f.base z = f.base x → z = x) ↔
      ∀ᶠ z in 𝓝 x, z ∈ Q.locus → z ∈ P.locus := by
    rw [show Q.locus = {z | f.base z = f.base x} from fibre_locus _ _]
    exact ⟨fun w => w.mono (fun z t l => (t l).symm ▸ h),
      fun w => w.mono fun z t l => a.2 (t l) h l⟩
  rw [e]
  constructor
  · intro c
    have k := (strict_iff (Q := Q) h).mpr c
    have t : StrictMono (fun n => lengthAt P f n (f.base x)) :=
      fun i j u => (a.colength h j).strict (a.colength h i) (k u)
    exact t.id_le
  intro v u
  obtain ⟨k,w⟩ := exponent_iff.mp u
  let n := lengthAt P f k (f.base x) + 1
  have l : step P Q x k ≤ step P Q x n :=
    sup_le le_sup_left (w.trans le_sup_left)
  have r := (a.colength h k).anti (a.colength h n) l
  exact (Nat.lt_succ_self _).not_ge ((v n).trans r)

def large (P : ClosedIdeal X) (f : X ⟶ Y) : Set Y :=
  {y | ∀ n, n ≤ lengthAt P f n y}

theorem ProperInjective.analytic (a : ProperInjective f P) : AnalyticSubset Y.A (large P f) := by
  have t : large P f = ⋂ n : ℕ,
      Forster.rankLocus (ProperImage.directStructure (restriction P f n)) n :=
    Set.ext fun _ => by rw [mem_iInter]; rfl
  rw [t]
  exact AnalyticSets.arbitrary Y.atlas _ fun n =>
    Forster.rank_analytic (ProperImage.coherent _ (a.restrict n).1) n
end Oka.Grauert.AnalyticSpace.FibreDimension
