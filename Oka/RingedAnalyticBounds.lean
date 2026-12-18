module

public import Oka.RingedAnalyticGrauert
public import Oka.GrauertLocalRelativeVanishing
public import Oka.GrauertLocalCompactBound

/-! Uniform local and compact vanishing bounds for sheaves on complex ringed spaces, with no global separation or countability assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.LocallyAnalytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}
variable (a : LocallyAnalytic R d) (b : LocallyAnalytic S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R}

include a b m

theorem vanishing (h : ProperSupport f M) (s : SeparatedOnSupport f M) (y : Y) :
    ∃ (P : Opens Y) (n : ℕ), y ∈ P ∧ ∀ {L : SheafOfModules.{0} R},
      moduleSupport L ⊆ moduleSupport M → Coherent R L → ∀ q ≥ n,
        ZeroOn (((direct σ).rightDerived q).obj L) P :=
  grauert_separated_vanishing (a.lift b m) a.atlas b.atlas h s y

theorem compact_bound (h : ProperSupport f M) (s : SeparatedOnSupport f M)
    {F : Set Y} (t : IsCompact F) :
    ∃ (P : Opens Y) (n : ℕ), F ⊆ P ∧ ∀ {L : SheafOfModules.{0} R},
      moduleSupport L ⊆ moduleSupport M → Coherent R L → ∀ q ≥ n,
        ZeroOn (((direct σ).rightDerived q).obj L) P := by
  choose P r e z using a.vanishing b m h s
  obtain ⟨l,i⟩ := t.elim_finite_subcover (fun x => (P x : Set Y))
    (fun x => (P x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,e x⟩)
  refine ⟨l.sup P,l.sup r,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,u⟩ := Set.mem_iUnion₂.mp (i hx)
    exact (show P y ≤ l.sup P from Finset.le_sup hy) u
  · intro L j k q bq
    apply zeroOn_iff.mpr
    exact Finset.sup_le fun y hy => ZeroOn.le_off (z y j k q ((Finset.le_sup hy).trans bq))

theorem proper_bound (h : IsProperMap f) (s : IsSeparatedMap f) {F : Set Y} (t : IsCompact F) :
    ∃ (P : Opens Y) (n : ℕ), F ⊆ P ∧ ∀ {L : SheafOfModules.{0} R},
      Coherent R L → ∀ q ≥ n, ZeroOn (((direct σ).rightDerived q).obj L) P := by
  obtain ⟨P,n,i,k⟩ := a.compact_bound b m
    (properSupport_of_proper h (SheafOfModules.unit R)) (separated_on_support s) t
  exact ⟨P,n,i,fun {L} l => k (ProperBase.support_unit L) l⟩
end Oka.Grauert.Ringed.LocallyAnalytic
