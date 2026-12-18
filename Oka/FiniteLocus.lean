module

public import Oka.LocalSeparation
public import Oka.FibreCriterion
public import Oka.DerivedPush

/-! The finite-fibre locus is open. On that one open set all positive direct images of all coherent sheaves vanish simultaneously. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Fibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {U V : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Relative Remmert
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]


theorem finite_isOpen (g : Map A B f) (a : Atlas A) (b : Atlas B) (h : IsProperMap f) :
    IsOpen {p | (Fiber f p).Finite} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨V,hv,hs⟩ := saturated a h hp
  exact mem_of_superset (V.isOpen.mem_nhds hv) fun _ hy =>
    finite_of_separates g a b h (along_fibre hs hy)

def finiteLocus (g : Map A B f) (a : Atlas A) (b : Atlas B) (h : IsProperMap f) : Opens Y :=
  ⟨_,finite_isOpen g a b h⟩

theorem infinite_closed (g : Map A B f) (a : Atlas A) (b : Atlas B) (h : IsProperMap f) :
    IsClosed {p | (Fiber f p).Infinite} :=
  (finite_isOpen g a b h).isClosed_compl

theorem vanishing_on_finite (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) {M : SheafOfModules.{0} R} (hm : Coherent R M) (q : ℕ) :
    ZeroOn (derived u.σ M (q+1)) (finiteLocus g a b h) :=
  zeroOn_iff.mpr fun _ hp => vanish_at u a b h hp hm q

theorem finiteLocus_iff (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) (U : Opens Y) :
    U ≤ finiteLocus g a b h ↔ ∀ (M : SheafOfModules.{0} R), Coherent R M →
      ZeroOn (derived u.σ M 1) U := by
  constructor
  · exact fun i _ hm => ZeroOn.mono (vanishing_on_finite u a b h hm 0) i
  intro hv p hp
  exact (finite_iff_pairs u a b h p).mpr fun x y _ =>
    ZeroOn.le_off (hv _ (pair_coherent T a x y)) hp

theorem global_finite (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) :
    FiniteOver f ↔ ∀ (M : SheafOfModules.{0} R), Coherent R M →
      IsZero (((direct u.σ).rightDerived 1).obj M) := by
  refine ⟨fun hf M _ => higher_zero u.σ hf 0 M,fun hz => ?_⟩
  have ht : (⊤ : Opens Y) ≤ finiteLocus g a b h := by
    apply (finiteLocus_iff u a b h ⊤).mpr
    intro M hm V _ s
    have e := (IsZero.iff_id_eq_zero _).mp (hz M hm)
    exact congrArg (fun α => action α V s) e
  exact ⟨fun p => ht (show p ∈ (⊤ : Opens Y) from trivial),
    fun _ _ hc => neighbourhood h hc⟩

theorem global_paired (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) :
    FiniteOver f ↔ ∀ x y : X, x ≠ y → f x = f y →
      IsZero (((direct u.σ).rightDerived 1).obj (reducedIdeal T {x,y})) := by
  refine ⟨fun hf _ _ _ _ => higher_zero u.σ hf 0 _,fun hz => ?_⟩
  refine ⟨fun p => (finite_iff_pairs u a b h p).mpr ?_,fun _ _ hc => neighbourhood h hc⟩
  intro x y hxy hmem
  have he : f x.val = f y.val :=
    (show f x.val = p from x.property).trans (show f y.val = p from y.property).symm
  have hi := (IsZero.iff_id_eq_zero _).mp (hz x y (fun h => hxy (Subtype.ext h)) he)
  exact hmem ⟨⊤,trivial,fun {_} _ s => congrArg (fun α => action α _ s) hi⟩

end Oka.Grauert.Fibres
