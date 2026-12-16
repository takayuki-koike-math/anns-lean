module

public import ANNS.ChapterII.GeometricDescentClopen
public import ANNS.ChapterII.OpenRankFull

/-! # ANNS II.3.103. Decompose morphisms by the pair of local ranks, without a global bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

namespace Locus

variable {M N : Modules.Mod (space B)} (h : FiniteLocallyFree M) (k : FiniteLocallyFree N)
    (p : ℕ × ℕ)

def common (p : ℕ × ℕ) : Opens S := part h p.1 ⊓ part k p.2

theorem common_cover : iSup (common h k) = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨(number h x,number k x),rfl,rfl⟩

theorem common_disjoint :
    Pairwise (fun i j ↦ Disjoint (common h k i) (common h k j)) := by
  intro i j hij
  rw [disjoint_iff]
  refine bot_unique fun x hx ↦ False.elim (hij (Prod.ext ?_ ?_))
  · exact (show number h x = i.1 from hx.1.1).symm.trans hx.2.1
  · exact (show number k x = i.2 from hx.1.2).symm.trans hx.2.2

open FunctionRegularity.OpenRestriction
variable {C : ∀ p, Functions (TopCat.of (common h k p))}
    (a : ∀ p, Compatible (common h k p) B.toFunctionRegularity (C p).toFunctionRegularity)

def sourceFrames (p : ℕ × ℕ) : Frames ((restrict (a p)).obj M) p.1 :=
  frames (a p) h inf_le_left

def targetFrames (p : ℕ × ℕ) : Frames ((restrict (a p)).obj N) p.2 :=
  frames (a p) k inf_le_right

def morphisms : (M ⟶ N) ≃ (∀ p, (restrict (a p)).obj M ⟶ (restrict (a p)).obj N) :=
  OpenRank.homEquiv (X := space B) (B := common h k) (H := fun p ↦ (C p).sheaf)
    (fun p ↦ coefficients (a p)) (common_cover h k) (common_disjoint h k)

theorem morphisms_apply (u : M ⟶ N) :
    morphisms h k a u p = (restrict (a p)).map u := rfl

end Locus

end ANNS.ChapterII.Ringed.GeometricDescent
