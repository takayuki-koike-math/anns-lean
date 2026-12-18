module

public import Oka.DimensionVanishingPlane
public import Oka.DimensionVanishingBasis
public import Oka.DimensionVanishingPatching

/-! Avoiding a whole block on the support uses only as many Stein opens as there are coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {k : ℕ} {C K L E F G : Set X}
variable {U V W : Opens X} {t : X → Fin k → ℂ} {D B : Fin k → Set ℂ}
variable {A : Functions X} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {M : SheafOfModules.{0} R}
variable (J : InjectiveResolution M) (T : Thickening R A) (m : Coherent R M)

def Coordinates (A : Functions X) (V : Opens X) (t : X → Fin k → ℂ) : Prop :=
  ∀ i, ∃ s : (onOpen A V).Global, ∀ x : V, (onOpen A V).val s x = t x.val i

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem avoid (v : SteinOpen A V) (a : Coordinates A V t)
    (b : ∀ i, IsClosed (D i)) (i : Fin k) :
    ∃ U : Opens X, SteinOpen A U ∧ ∀ x : X, x ∈ U ↔ x ∈ V ∧ t x i ∉ D i := by
  obtain ⟨s,e⟩ := a i
  let P : Opens V := ⟨(onOpen A V).val s ⁻¹' (D i)ᶜ,
    (b i).isOpen_compl.preimage ((onOpen A V).continuous s)⟩
  have l (x : V) : x.val ∈ Open.up V P ↔ (onOpen A V).val s x ∈ (D i)ᶜ := by
    change x.val ∈ (Subtype.val : V → X) '' (P : Set V) ↔ x ∈ P
    exact Subtype.val_injective.mem_set_image
  refine ⟨Open.up V P,plane v s _ (Open.up_le V) l,fun x => ?_⟩
  constructor
  · intro h
    let y : V := ⟨x,Open.up_le V h⟩
    have g := (l y).mp h
    rw [e] at g
    exact ⟨y.property,g⟩
  · rintro ⟨hx,r⟩
    apply (l ⟨x,hx⟩).mpr
    rwa [e]

include T m in
theorem whole (v : SteinOpen A V) (a : Coordinates A V t)
    (b : ∀ i, IsClosed (D i)) (c : IsClosed (block C t D))
    (l : ∀ x ∈ V, x ∈ moduleSupport M → x ∈ C) :
    Above J (outside V c) k := by
  choose Ω r e using avoid v a b
  have g : Finset.univ.sup Ω ≤ outside V c := by
    apply Finset.sup_le
    intro i _ x hx
    obtain ⟨xv,n⟩ := (e i x).mp hx
    exact ⟨xv,fun h => n (h.2 i)⟩
  have j : Carries M (outside V c) (Finset.univ.sup Ω) := by
    intro x hx xs
    have ne : ¬ ∀ i, t x i ∈ D i := fun h => hx.2 ⟨l x hx.1 xs,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp ne
    exact (show Ω i ≤ Finset.univ.sup Ω from Finset.le_sup (Finset.mem_univ i))
      ((e i x).mpr ⟨hx.1,hi⟩)
  intro n hn
  apply j.exact J g
  rw [← top_inf_eq (Finset.univ.sup Ω)]
  apply exact_cover J Ω _ _ (by simpa using hn)
  intro s _ h
  rw [top_inf_eq]
  exact Perfect.acyclic T m (finite_stein Ω r s h)
end Oka.Grauert.DimensionVanishing
