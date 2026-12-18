module

public import Oka.GermFamilyMorphism

/-! A criterion for existence and uniqueness of a map of ringed spaces with specified homomorphisms of stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GermFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y} {P Q : Opens X} {x : X}
variable {φ : ∀ x : X, stalk S (f x) →+* stalk R x}

def Induces (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (φ : ∀ x : X, stalk S (f x) →+* stalk R x) : Prop :=
  ∀ (U : Opens Y) (a : Coeff S U) (x : X) (hx : f x ∈ U),
    germ R (show x ∈ pre f U from hx) (pull σ U a) = φ x (germ S hx a)

theorem induces (k : Realizable φ) : Induces (morphism k) φ :=
  fun _ _ _ hx => pull_germ k hx _

variable {σ τ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R}

theorem Induces.realizable (h : Induces σ φ) : Realizable φ := by
  intro U a z
  exact ⟨pre f U,le_rfl,z.property,pull σ U a,fun y => h U a y.val y.property⟩

theorem ext (h : ∀ (U : Opens Y) (a : Coeff S U), pull σ U a = pull τ U a) :
    σ = τ := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply RingCat.hom_ext
  ext a
  exact h U.unop a

theorem Induces.unique (h : Induces σ φ) (k : Induces τ φ) : σ = τ := by
  apply ext
  intro U a
  apply germ_ext
  intro z
  exact (h U a z.val z.property).trans (k U a z.val z.property).symm

theorem iff_existsUnique : Realizable φ ↔
    ∃! σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R, Induces σ φ := by
  constructor
  · intro k
    exact ⟨morphism k,induces k,fun _ h => h.unique (induces k)⟩
  rintro ⟨_,h,_⟩
  exact h.realizable
end Oka.Grauert.GermFamily
