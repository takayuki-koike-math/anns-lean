module

public import Oka.GermFamilyGlue

/-! Realization of compatible local prescriptions on stalks as a morphism of sheaves of rings over a continuous map. -/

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

def Realizable (φ : ∀ x : X, stalk S (f x) →+* stalk R x) : Prop :=
  ∀ (U : Opens Y) (s : Coeff S U),
    Local (fun z : pre f U => φ z.val (germ S (show f z.val ∈ U from z.property) s))

variable (k : Realizable φ)

def sectionOf (U : Opens Y) (s : Coeff S U) : Coeff R (pre f U) :=
  (glue (k U s)).exists.choose

theorem section_germ (t : f x ∈ U) (s : Coeff S U) :
    germ R (show x ∈ pre f U from t) (sectionOf k U s) = φ x (germ S t s) :=
  (glue (k U s)).exists.choose_spec ⟨x,t⟩

def hom (U : Opens Y) : Coeff S U →+* Coeff R (pre f U) where
  toFun := sectionOf k U
  map_one' := by
    apply germ_ext
    intro z
    rw [section_germ k (show f z.val ∈ U from z.property),map_one,map_one,map_one]
  map_zero' := by
    apply germ_ext
    intro z
    rw [section_germ k (show f z.val ∈ U from z.property),map_zero,map_zero,map_zero]
  map_add' := by
    intro a b
    apply germ_ext
    intro z
    have hz : f z.val ∈ U := z.property
    rw [section_germ k hz,map_add,map_add,map_add,section_germ k hz,section_germ k hz]
  map_mul' := by
    intro a b
    apply germ_ext
    intro z
    have hz : f z.val ∈ U := z.property
    rw [section_germ k hz,map_mul,map_mul,map_mul,section_germ k hz,section_germ k hz]

theorem natural (i : V ≤ U) (a : Coeff S U) :
    ρ R (pre_le f i) (hom k U a) = hom k V (ρ S i a) := by
  apply germ_ext
  intro z
  have h : f z.val ∈ V := z.property
  change germ R _ (ρ R _ (sectionOf k U a)) = germ R _ (sectionOf k V _)
  rw [StalkRing.restrict,section_germ k (i h),section_germ k h,StalkRing.restrict]

def morphism :
    S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R where
  hom := {
    app U := RingCat.ofHom (hom k U.unop)
    naturality := by
      intro U V i
      apply RingCat.hom_ext
      ext s
      exact (natural k i.unop.le s).symm }

theorem pull_germ (t : f x ∈ U) (s : Coeff S U) :
    germ R (show x ∈ pre f U from t) (pull (morphism k) U s) = φ x (germ S t s) :=
  section_germ k t s
end Oka.Grauert.GermFamily
