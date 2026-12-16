module

public import ANNS.ChapterII.RankDescentHomRank
public import ANNS.ChapterII.RingedRank

/-! # ANNS II.3.103. Local bases of the right size and the clopen rank decomposition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open Twist
variable [∀ x : X, Nontrivial (X.presheaf.stalk x)] (h : FiniteLocallyFree M)

theorem Triv.rankAt (e : Triv M U r) {x : X} (hx : x ∈ U) :
    RankAt M x r := by
  refine ⟨U,hx,?_⟩
  intro T hT k
  have : Nontrivial (R X T) := by
    refine ⟨0,1,fun e ↦ ?_⟩
    have he := congrArg (X.presheaf.germ T x hT).hom e
    rw [map_zero,map_one] at he
    exact zero_ne_one he
  rw [(e.coord k).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem Triv.rank_eq (e : Triv M U r) {x : X} (hx : x ∈ U) : rank h x = r :=
  RankAt.unique (rank_exists h x).choose_spec (e.rankAt hx)

theorem exists_frame (x : X) : ∃ U : Opens X, x ∈ U ∧ Nonempty (Triv M U (rank h x)) := by
  obtain ⟨U,hx,t,⟨e⟩⟩ := locally_trivial h x
  exact ⟨U,hx,by rw [e.rank_eq h hx]; exact ⟨e⟩⟩

theorem rank_iff_constant : Rank M r ↔ ∀ x : X, rank h x = r := by
  refine ⟨fun k x ↦ rank_fixed k x,fun k ↦ ?_⟩
  choose D hx e using exists_frame h
  exact (show Frames M r from ⟨X,D,top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hx x⟩,
    fun x ↦ by rw [← k x]; exact (e x).some⟩).rank

def level (r : ℕ) : Opens X :=
  ⟨{x | rank h x = r},(IsLocallyConstant.iff_isOpen_fiber.mp (rank_locally_constant h)) r⟩

theorem mem_level (x : X) : x ∈ level h r ↔ rank h x = r := Iff.rfl

theorem closed_level (r : ℕ) : IsClosed (level h r : Set X) :=
  isClosed_eq (rank_locally_constant h).continuous continuous_const

theorem level_cover : iSup (level h) = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨rank h x,rfl⟩

theorem level_disjoint : Pairwise (fun r s ↦ Disjoint (level h r) (level h s)) := by
  intro r s hrs
  rw [disjoint_iff]
  exact bot_unique fun x hx ↦ False.elim (hrs (((mem_level h x).mp hx.1).symm.trans
    ((mem_level h x).mp hx.2)))

end ANNS.ChapterII.Ringed.RankDescent
