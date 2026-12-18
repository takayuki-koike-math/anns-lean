module

public import Oka.NormalizeNormalAt

/-! Normality by analytic extension agrees with integral closedness of the actual local ring. -/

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

theorem normalAt_iff_surjective (a : Atlas A) :
    NormalAt A p ↔ Function.Surjective (scalarAt A p) := by
  constructor
  · intro n x
    obtain ⟨U,_,h,s,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens X) from trivial)
    obtain ⟨g,⟨D,k,r,t⟩,e⟩ := n _ (descend_weak a s h)
    refine ⟨germ A.R k r,(scalar_germ_iff a k h r s).mpr (EventuallyEq.trans ?_ e.symm)⟩
    filter_upwards [(D.isOpen.eventually_mem k).filter_mono nhdsWithin_le_nhds] with x hx
    exact (sectionFn_apply r hx).trans (t _)
  intro j f hf
  obtain ⟨U,h,s,e⟩ := weak_represent a hf
  obtain ⟨x,hx⟩ := j (germ (imageRing A) h s)
  obtain ⟨D,_,k,r,rfl⟩ := StalkRing.repr x h
  exact ⟨_,sectionFn_hol (A := A) r k,e.trans ((scalar_germ_iff a k h r s).mp hx).symm⟩

theorem normalAt_iff_bijective (a : Atlas A) :
    NormalAt A p ↔ Function.Bijective (scalarAt A p) :=
  (normalAt_iff_surjective a).trans
    ⟨fun h => ⟨scalar_injective a p,h⟩,fun h => h.2⟩

/-- Analytic normality is equivalent to integral closedness in the total ring
of fractions of the actual stalk. -/
theorem normalAt_iff_integrallyClosed (a : Atlas A) :
    NormalAt A p ↔ IsIntegrallyClosed (baseStalk A p) := by
  rw [normalAt_iff_surjective a,isIntegrallyClosed_iff (FractionRing (baseStalk A p))]
  constructor
  · intro t x hx
    let z : Closure (baseStalk A p) := ⟨x,hx⟩
    obtain ⟨r,hr⟩ := t ((integralEquiv a p).symm z)
    refine ⟨r,(integral_scalar a r).symm.trans ?_⟩
    rw [hr,AlgEquiv.apply_symm_apply]
  intro t z
  obtain ⟨r,hr⟩ := t (integralEquiv a p z).property
  exact ⟨r,(integralEquiv a p).injective (Subtype.ext ((integral_scalar a r).trans hr))⟩

theorem normal_iff_integrallyClosed (a : Atlas A) :
    Normal A ↔ ∀ p, IsIntegrallyClosed (baseStalk A p) :=
  forall_congr' fun _ => normalAt_iff_integrallyClosed a

theorem normalized_integrallyClosed [T2Space X] [LocallyCompactSpace X] (a : Atlas A)
    (w : Branch A) : IsIntegrallyClosed (baseStalk (functions A) w) :=
  (normal_iff_integrallyClosed (atlas a)).mp (normal a) w
end Oka.Grauert.Normalize
