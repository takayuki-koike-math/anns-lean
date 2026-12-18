module

public import Oka.NormalizeIntegrallyClosed
public import Oka.NormalizeLocalDomain
public import Oka.AnalyticStalkNoetherian

/-! Normal analytic stalks are integrally closed domains. This applies to each branch independently. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

theorem reduced_stalk (A : Functions X) (p : X) : IsReduced (baseStalk A p) := by
  constructor
  rintro x ⟨n,h⟩
  obtain ⟨U,_,k,s,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens X) from trivial)
  rw [← map_pow] at h
  obtain ⟨D,hp,i,e⟩ := StalkRing.vanishes h
  rw [map_pow] at e
  have t : ρ A.R i s = 0 := by
    apply A.ext
    intro z
    rw [map_zero]
    apply eq_zero_of_pow_eq_zero (n := n)
    rw [← map_pow,e,map_zero]
  rw [← StalkRing.restrict A.R i hp,t,map_zero]

theorem NormalAt.domain (n : NormalAt A p) (a : Atlas A) : IsDomain (baseStalk A p) := by
  have := reduced_stalk A p
  have := StalkRing.reduced_noetherian a p
  have := StalkRing.isLocal A.trivialThickening a p
  have := (normalAt_iff_integrallyClosed a).mp n
  exact normal_domain _

theorem normalAt_iff_domain (a : Atlas A) :
    NormalAt A p ↔ IsDomain (baseStalk A p) ∧ IsIntegrallyClosed (baseStalk A p) :=
  ⟨fun n => ⟨n.domain a,(normalAt_iff_integrallyClosed a).mp n⟩,
    fun h => (normalAt_iff_integrallyClosed a).mpr h.2⟩

theorem normalized_domain [T2Space X] [LocallyCompactSpace X] (a : Atlas A) (w : Branch A) :
    IsDomain (baseStalk (functions A) w) ∧
      IsIntegrallyClosed (baseStalk (functions A) w) :=
  (normalAt_iff_domain (atlas a)).mp (normal a w)
end Oka.Grauert.Normalize
