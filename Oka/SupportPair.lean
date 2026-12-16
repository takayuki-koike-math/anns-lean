module

public import Oka.SupportModel
public import Oka.ProperSupport

/-! Separate the geometry of nested Stein opens from the condition of containing the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} A.R} {N : SheafOfModules.{0} R}



/-- Nested finite families. Their union need not contain the entire fibre. -/
structure SteinPair (A : Functions X) (p : Y) where
  I : Type
  s : Finset I
  large : I → Opens X
  small : I → Opens X
  bigStein : ∀ i, SteinOpen A (large i)
  smallStein : ∀ i, SteinOpen A (small i)
  compact : ∀ i, IsCompact (closure (small i : Set X))
  inside : ∀ i, closure (small i : Set X) ⊆ large i
  base : Opens Y
  mem : p ∈ base

namespace SteinPair
variable (C : SteinPair A p)

def Covers (f : TopCat.of X ⟶ TopCat.of Y) (N : SheafOfModules.{0} R) :=
  Carries N (pre f C.base) (C.s.sup C.small)

theorem le : C.small ≤ C.large := fun i _ h => C.inside i (subset_closure h)

theorem covers_large (h : C.Covers f N) : Carries N (pre f C.base) (C.s.sup C.large) :=
  Carries.mono h le_rfl (Finset.sup_le fun i hi => (C.le i).trans (Finset.le_sup hi))

theorem covers_of_le {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {L : SheafOfModules.{0} S}
    (h : C.Covers f N) (e : moduleSupport L ⊆ moduleSupport N) : C.Covers f L :=
  fun x hx hs => h x hx (e hs)

theorem intersect_inside (s : Finset C.I) :
    closure (↑(s.inf C.small) : Set X) ⊆ ↑(s.inf C.large) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact fun _ _ => trivial
  | @insert i s _ ih =>
    rw [Finset.inf_insert,Finset.inf_insert]
    exact fun _ hx => ⟨C.inside i (closure_mono inter_subset_left hx),
      ih (closure_mono inter_subset_right hx)⟩

theorem intersect_compact (s : Finset C.I) (hs : s.Nonempty) :
    IsCompact (closure (↑(s.inf C.small) : Set X)) := by
  obtain ⟨i,hi⟩ := hs
  exact (C.compact i).of_isClosed_subset isClosed_closure (closure_mono
    (show (↑(s.inf C.small) : Set X) ⊆ C.small i from Finset.inf_le (f := C.small) hi))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]


theorem acyclic (g : Map A B f) (hM : Coherent A.R M) (hv : SteinOpen B V) :
    Intersections (Acyclic M) C.large C.s (pre f V) ∧
      Intersections (Acyclic M) C.small C.s (pre f V) :=
  ⟨fun t _ ht => ((finite_stein _ C.bigStein t ht).graph g hv).acyclic hM,
    fun t _ ht => ((finite_stein _ C.smallStein t ht).graph g hv).acyclic hM⟩


theorem exact (g : Map A B f) (hM : Coherent A.R M) (hv : SteinOpen B V)
    (h : C.Covers f M) (i : V ≤ C.base) (J : InjectiveResolution M) {n : ℕ}
    (hn : C.s.card ≤ n+1) : Resolution.ExactOn J (pre f V) n := by
  have hc := Carries.mono h (pre_le f i) (le_refl _)
  apply hc.restrict.exact J inf_le_left
  exact exact_cover J C.small C.s (C.acyclic g hM hv).2 hn

abbrev reduction (g : Map A B f) (M : SheafOfModules.{0} A.R) :=
  Cech.shrinkCover g.ringMap C.le M C.s.toList

theorem leray (g : Map A B f) (hM : Coherent A.R M) (hv : SteinOpen B V) :
    Cech.Leray M C.large (pre f V) C.s.toList ∧ Cech.Leray M C.small (pre f V) C.s.toList := by
  obtain ⟨h₁,h₂⟩ := C.acyclic g hM hv
  exact ⟨Cech.Leray.of_intersections (by simpa using h₁),
    Cech.Leray.of_intersections (by simpa using h₂)⟩

end SteinPair

end Oka.Grauert
