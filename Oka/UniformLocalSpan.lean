module

public import Oka.UniformCoherence

/-! The germwise construction agrees with the local-span sieve of a free presentation, including families of arbitrary cardinality. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

variable (s : T → Sec M ⊤) (hM : Coherent R M)

abbrev hull := SiteSections.localSpan M (Thickening.asSection ∘ s)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem minimal (K : M.Submodule)
    (h : ∀ (V : Opens X) (t : T), rst M (le_top (a := V)) (s t) ∈ K.obj (op V))
    (U : Opens X) : (hull s).obj (op U) ≤ K.obj (op U) := by
  intro x hx
  apply K.isSheaf x
  intro p hp
  obtain ⟨W,i,hx',hw⟩ := hx p hp
  refine ⟨W,i,?_,hw⟩
  change rst M i.le x ∈ Submodule.span (Coeff R W) (range fun t => rst M le_top (s t)) at hx'
  have le : Submodule.span (Coeff R W) (range fun t => rst M le_top (s t)) ≤
      (show Submodule (Coeff R W) (Sec M W) from K.obj (op W)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact h W t
  exact le hx'

include D a hM

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem hull_eq : hull s = JetInterpolation.condition c (spanOf c s) := by
  apply SheafOfModules.Submodule.ext
  apply PresheafOfModules.Submodule.ext
  intro U
  refine le_antisymm (minimal s _ ?_ U.unop) ?_
  · intro V t p hp
    change ComplexStalk.germ c M hp (rst M le_top (s t)) ∈ _
    rw [ComplexStalk.at_res]
    exact family_mem c s trivial t
  intro x hx p hp
  obtain ⟨F,h⟩ := finite_at D c a hM s (show p ∈ (⊤ : Opens X) from trivial)
  have e : ComplexStalk.germ c M hp x ∈ familyAt c s trivial := hx p hp
  rw [h,expression] at e
  obtain ⟨W,i,hw,r,hr⟩ := e
  obtain ⟨V,hv,j,k,eq⟩ := ComplexStalk.common hr
  rw [lin_cut] at eq
  refine ⟨V,homOfLE k,?_,hv⟩
  change rst M k x ∈ Submodule.span (Coeff R V) (range fun t => rst M le_top (s t))
  rw [← eq,lin]
  apply Submodule.sum_mem
  intro t _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t.val,rfl⟩)

include c in
theorem hull_coherent : Coherent R (hull s).toSheafOfModules := by
  rw [hull_eq D c a s hM]
  exact coherent D c a s hM
end Oka.Grauert.Uniformity
