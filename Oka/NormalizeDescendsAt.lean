module

public import Oka.NormalizeProperFibre
public import Oka.NormalizeCokernel
public import Oka.NormalizeOpen
public import Oka.GrauertDegreeZero

/-! Identify analytic descent with surjectivity on the stalk of the structure map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

/-- Descent of functions defined near the entire fibre. -/
def DescendsAt (_ : Grauert.Map B A j) (p : X) : Prop :=
  ∀ r : Y → ℂ, (∀ y, j y = p → Hol B y r) →
    ∃ f, Hol A p f ∧ ∀ᶠ x in 𝓝 p, ∀ y, j y = x → f x = r y

theorem descendsAt_of_surjective (c : IsClosedMap j)
    (t : Function.Surjective (AtPoint.morph p (pullUnit u))) : DescendsAt u p := by
  intro r hr
  obtain ⟨D,hd,ho,hp⟩ := mem_nhds_iff.mp (closed_near c fun y e => (hr y e).near)
  let U : Opens X := ⟨D,ho⟩
  obtain ⟨a,e⟩ := Normalize.glue (A := B) (U := pre j U) (f := r)
    (fun y hy => hd hy y rfl)
  obtain ⟨V,i,hv,b,l⟩ := (local_surjective (pullUnit u)).mp t U hp a
  change pull u.ringMap V b = ρ B.R (pre_le j i) a at l
  refine ⟨_,sectionFn_hol b hv,?_⟩
  filter_upwards [V.isOpen.mem_nhds hv] with x hx y hy
  subst x
  let w : pre j V := ⟨y,hx⟩
  rw [sectionFn_apply b hx,← u.ev b w,l,B.res,e]

theorem DescendsAt.surjective (t : DescendsAt u p) :
    Function.Surjective (AtPoint.morph p (pullUnit u)) := by
  apply (local_surjective (pullUnit u)).mpr
  intro U hu a
  change Coeff B.R (pre j U) at a
  obtain ⟨f,⟨V,hv,b,e⟩,h⟩ := t (sectionFn B _ a) fun y hy =>
    sectionFn_hol a (show j y ∈ U by rwa [hy])
  obtain ⟨S,hs,ho,hp⟩ := mem_nhds_iff.mp h
  let W : Opens X := (U ⊓ V) ⊓ ⟨S,ho⟩
  have i : W ≤ U := le_trans inf_le_left inf_le_left
  have k : W ≤ V := le_trans inf_le_left inf_le_right
  refine ⟨W,i,⟨⟨hu,hv⟩,hp⟩,ρ A.R k b,?_⟩
  change pull u.ringMap W (ρ A.R k b) = ρ B.R (pre_le j i) a
  apply B.ext
  intro y
  rw [u.ev,A.res,e,B.res]
  exact (hs y.property.2 y.val rfl).trans (sectionFn_apply a (pre_le j i y.property))

theorem descendsAt_iff (c : IsClosedMap j) : DescendsAt u p ↔
    Function.Surjective (AtPoint.morph p (pullUnit u)) :=
  ⟨DescendsAt.surjective,descendsAt_of_surjective c⟩
end Oka.Grauert.Normalize
