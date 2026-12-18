module

public import Oka.GrauertLocalVanishing
public import Oka.ProperLinearBound

/-! Uniform bounds near a compact subset of the base. For a proper map the bound is independent of every coherent coefficient sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {f : TopCat.of X ⟶ TopCat.of Y}

variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable [T2Space X] [T2Space Y]

theorem grauert_compact_bound (a : Atlas A) (b : Atlas B) (h : ProperSupport f M)
    {K : Set Y} (c : IsCompact K) :
    ∃ (V : Opens Y) (d : ℕ), K ⊆ V ∧ ∀ {L : SheafOfModules.{0} R},
      moduleSupport L ⊆ moduleSupport M → Coherent R L → ∀ q ≥ d,
        ZeroOn (((direct u.σ).rightDerived q).obj L) V := by
  choose P d e z using grauert_hausdorff_vanishing u a b h
  obtain ⟨s,i⟩ := c.elim_finite_subcover (fun x => (P x : Set Y))
    (fun x => (P x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,e x⟩)
  refine ⟨s.sup P,s.sup d,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,t⟩ := Set.mem_iUnion₂.mp (i hx)
    exact (show P y ≤ s.sup P from Finset.le_sup hy) t
  · intro L j l q k
    apply zeroOn_iff.mpr
    exact Finset.sup_le fun y hy => ZeroOn.le_off (z y j l q ((Finset.le_sup hy).trans k))

theorem grauert_proper_bound (a : Atlas A) (b : Atlas B) (h : IsProperMap f)
    {K : Set Y} (c : IsCompact K) :
    ∃ (V : Opens Y) (d : ℕ), K ⊆ V ∧ ∀ {L : SheafOfModules.{0} R},
      Coherent R L → ∀ q ≥ d, ZeroOn (((direct u.σ).rightDerived q).obj L) V := by
  obtain ⟨V,d,i,k⟩ := grauert_compact_bound u a b
    (properSupport_of_proper h (SheafOfModules.unit R)) c
  exact ⟨V,d,i,fun {L} l => k (ProperBase.support_unit L) l⟩

theorem grauert_global_bound [CompactSpace Y] (a : Atlas A) (b : Atlas B) (h : IsProperMap f) :
    ∃ d, ∀ {L : SheafOfModules.{0} R}, Coherent R L → ∀ q ≥ d,
      IsZero (((direct u.σ).rightDerived q).obj L) := by
  obtain ⟨V,d,i,k⟩ := grauert_proper_bound u a b h isCompact_univ
  refine ⟨d,?_⟩
  intro L l q j
  apply (IsZero.iff_id_eq_zero _).mpr
  ext W x
  exact k l q j (fun _ _ => i trivial) x
end Oka.Grauert
