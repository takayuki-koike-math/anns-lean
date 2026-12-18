module

public import Oka.PrincipalPartsFree
public import Oka.PrincipalPartsBase
public import Oka.RingedBackUnit

/-! A uniform one-order test for local freeness after restriction to the actual fibres of an arbitrary map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

open LocalRank

abbrev fibreRing (f : X ⟶ Y) := relativeLength f (SheafOfModules.unit X.R)

theorem fibre_ring (f : X ⟶ Y) (x : X) :
    fibreRing f x = ring (onFibre f (f.base x) x rfl) := by
  let F := closedFibre f (f.base x)
  let z := onFibre f (f.base x) x rfl
  rw [← structure_eq z]
  exact funext fun n => length_iso (Ringed.backUnit F.inclusion.lift.σ) z n

def FibreFree (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (x : X) : Prop :=
  FreeNear ((pull (closedFibre f (f.base x)).inclusion).obj M)
    (onFibre f (f.base x) x rfl) (relativeLength f M x 0)

theorem fibre_free_iff (f : X ⟶ Y) (m : Coherent X.R M) (x : X) :
    FibreFree f M x ↔ ∀ k, ∃ n ≥ k, MaximalGrowth (relativeLength f M x) (fibreRing f x) n := by
  rw [fibre_ring]
  exact PrincipalParts.free_iff (coherent_pull _ m) (onFibre f (f.base x) x rfl)

theorem fibre_free_growth (f : X ⟶ Y) (t : FibreFree f M x) (n : ℕ) :
    MaximalGrowth (relativeLength f M x) (fibreRing f x) n := by
  let F := closedFibre f (f.base x)
  let z := onFibre f (f.base x) x rfl
  rw [fibre_ring]
  exact length_eq F.space.T F.space.scalars _ z F.space.atlas
    (RingHom.ext F.space.reduce_constant) t (n+1)

theorem fibre_free_test (f : X ⟶ Y) (m : Coherent X.R M) (c : IsCompact K) :
    ∃ (k : ℕ) (V : Opens X), K ⊆ V ∧ ∀ x ∈ V, ∀ n ≥ k, FibreFree f M x ↔
      relativeLength f M x n = relativeLength f M x 0 * fibreRing f x n := by
  obtain ⟨k,V,t,u⟩ := (relative_profile f m).eventual_pair (relative_profile f X.coherent) c
    MaximalGrowth
  exact ⟨k,V,t,fun x hx n i => ⟨fun e => fibre_free_growth f e n,
    fun e => (fibre_free_iff f m x).mpr (u x hx n i e)⟩⟩
end Oka.Grauert.AnalyticSpace.PrincipalParts
