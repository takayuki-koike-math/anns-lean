module

public import ANNS.ChapterII.RingedFiniteFlat
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.LocallyConstant.Basic

/-! # II.3.103. The rank of a finite locally free module is locally constant

The cardinalities of two local bases agree at a point because evaluation on
the intersection gives linear isomorphisms over a nonzero ring of sections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

open SheafOfModules

def RankAt (M : Modules.Mod X) (x : X) (n : ℕ) : Prop :=
  ∃ (U : Opens X), x ∈ U ∧ ∀ (T : Opens X), x ∈ T → T ≤ U →
    Module.finrank (R X T) (sec M T) = n

theorem RankAt.unique {x : X} {m n : ℕ} (h : RankAt M x m) (k : RankAt M x n) : m = n := by
  obtain ⟨U,u,f⟩ := h
  obtain ⟨V,v,g⟩ := k
  exact (f (U ⊓ V) ⟨u,v⟩ inf_le_left).symm.trans (g _ ⟨u,v⟩ inf_le_right)

variable [∀ x : X, Nontrivial (X.presheaf.stalk x)]

theorem rank_on (q : LocalGeneratorsData.{u} M) [q.IsLocallyFreeData] (i : q.I)
    [Finite (q.generators i).I] {x : X} (hx : x ∈ q.X i) :
    RankAt M x (Nat.card (q.generators i).I) := by
  refine ⟨q.X i,hx,?_⟩
  intro T h k
  have : Nontrivial (R X T) := by
    refine ⟨0,1,fun e ↦ ?_⟩
    have he := congrArg (X.presheaf.germ T x h).hom e
    rw [map_zero,map_one] at he
    exact zero_ne_one he
  let _ := Fintype.ofFinite (q.generators i).I
  rw [(freeSections q i k).finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

theorem rank_exists (h : FiniteLocallyFree M) (x : X) : ∃ n, RankAt M x n := by
  obtain ⟨q,hq,hf⟩ := h
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  have := (hf.isFiniteType i).finite
  exact ⟨_,rank_on q i hi⟩

def rank (h : FiniteLocallyFree M) (x : X) : ℕ := (rank_exists h x).choose

theorem rank_locally_constant (h : FiniteLocallyFree M) : IsLocallyConstant (rank h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have Hh := h
  obtain ⟨q,hq,hf⟩ := Hh
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  have := (hf.isFiniteType i).finite
  filter_upwards [(q.X i).isOpen.mem_nhds hi] with y hy
  exact (RankAt.unique (rank_exists h y).choose_spec (rank_on q i hy)).trans
    (RankAt.unique (rank_on q i hi) (rank_exists h x).choose_spec)

theorem rank_fixed {r : ℕ} (h : Rank M r) (x : X) : rank h.finite x = r := by
  have Hh := h
  obtain ⟨q,hq,e⟩ := Hh
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  have := Finite.of_equiv (Fin r) (e i).some.symm
  exact (RankAt.unique (rank_exists h.finite x).choose_spec (rank_on q i hi)).trans
    ((Nat.card_congr (e i).some).trans (Nat.card_fin r))

end Twist
end Descent
end ANNS.ChapterII.Ringed
