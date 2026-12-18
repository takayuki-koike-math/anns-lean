module

public import Oka.NormalizeWeakValues

/-! The direct image of the normalized structure sheaf is the weak function sheaf as rings. -/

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
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

theorem sections_res (a : Atlas A) (i : D ≤ U) (s : Coeff (imageRing A) U) :
    sectionsEquiv a D (ρ (imageRing A) i s) = weakRestrict A i (sectionsEquiv a U s) :=
  Subtype.ext (funext fun x => descend_res a s i x.property.1)

def presheafEquiv (a : Atlas A) :
    (imageRing A).obj ≅ weakPresheaf A :=
  NatIso.ofComponents (fun U => (sectionsEquiv a U.unop).toRingCatIso) (by
    intro U D i
    ext1
    apply RingHom.ext
    intro s
    exact sections_res a i.unop.le s)

/-- The sheaf of locally bounded functions holomorphic on the regular locus. -/
def weakSheaf (a : Atlas A) : TopCat.Sheaf RingCat.{0} (TopCat.of X) :=
  ⟨weakPresheaf A,TopCat.Presheaf.isSheaf_of_iso (X := TopCat.of X)
    (presheafEquiv a) (imageRing A).property⟩

/-- Ring sheaf identification, with multiplication and all restrictions. -/
def sheafEquiv (a : Atlas A) : imageRing A ≅ weakSheaf a where
  hom := ⟨(presheafEquiv a).hom⟩
  inv := ⟨(presheafEquiv a).inv⟩
  hom_inv_id := by ext1; exact (presheafEquiv a).hom_inv_id
  inv_hom_id := by ext1; exact (presheafEquiv a).inv_hom_id
end Oka.Grauert.Normalize
