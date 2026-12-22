module

public import ANNS.ChapterIII.ExhaustionRestriction
public import ANNS.ChapterIII.ExhaustionProfile
public import ANNS.ChapterIII.OpenComparison

/-! # ANNS III.2.185. Pullback, preserving strictness off the exceptional locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Contraction (open_complex)
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Plurisubharmonic Plurisubharmonic.Space Potentials
open scoped Topology ContDiff
variable {U V : Opens R.space} {Z : Set R.space} {D : Set T.space}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) {f : R ⟶ T}

/-- Biholomorphism on the specified complements, with the commutative square. -/
def Outside (f : R ⟶ T) (D : Set T.space) : Prop :=
  ∃ (V : Opens R.space) (U : Opens T.space),
    (V : Set R.space) = (f.val.base ⁻¹' D)ᶜ ∧ (U : Set T.space) = Dᶜ ∧
    ∃ e : R.restrict V ≅ T.restrict U,
      e.hom ≫ LocRingSpC.inclusion T U = LocRingSpC.inclusion R V ≫ f

theorem outside_of_contracts (d : Exceptional.Contracts f Z) :
    Outside f (f.val.base '' Z) := by
  unfold Outside
  rw [d.saturated]
  exact d.outside

attribute [local instance] OpenLift.incl_open

/-- On the complement we can pull back an arbitrary ambient extension
    condition, even one which is not stable under general holomorphic maps. -/
theorem pull_outside (r : Reduced R) (b : Outside f D)
    (d : f.val.base x ∉ D) {E : Type} {P : Condition E} {v : T.space → E}
    (e : Extends (base k) P v (f.val.base x)) :
    Extends (base h) P (v ∘ f.val.base) x := by
  obtain ⟨V,U,l,_,g,a⟩ := b
  have m : x ∈ (V : Set R.space) := l.symm ▸ (show x ∈ (f.val.base ⁻¹' D)ᶜ from d)
  let p : V := ⟨x,m⟩
  let y : U := (underlyingHomeo g) p
  have c : y.val = f.val.base x :=
    congrArg (fun u : R.restrict V ⟶ T => u.val.base p) a
  let j := g.inv ≫ LocRingSpC.inclusion R V
  have t : j ≫ f = LocRingSpC.inclusion T U := by
    dsimp [j]
    rw [Category.assoc,← a,g.inv_hom_id_assoc]
  have z : j.val.base y = x :=
    congrArg Subtype.val ((underlyingHomeo g).symm_apply_apply p)
  let := Modification.iso_open g.symm
  let : LocallyRingedSpace.IsOpenImmersion j.val :=
    Modification.comp_open g.symm.hom (LocRingSpC.inclusion R V)
  have i : (v ∘ f.val.base) ∘ j.val.base = (v ∘ (Subtype.val : U → T.space)) :=
    congrArg (fun u : T.restrict U ⟶ T => v ∘ u.val.base) t
  have w : Extends (base (open_complex k U)) P ((v ∘ f.val.base) ∘ j.val.base) y := by
    rw [i]
    exact open_restrict k U y (c.symm ▸ e)
  exact z ▸ open_push h r j y w

/-- The pullback through the actual ANNS morphism is smooth and psh even
    over the exceptional points, and strict away from them. -/
theorem pull_profile (r : Reduced R) (b : Outside f D) (p : IsProperMap f.val.base)
    {B : Opens T.space} {v : T.space → ℝ}
    (a : Profile B D v) (s : CkStrictOn (base k) ∞ v B)
    (e : ∀ x, x ∈ V ↔ f.val.base x ∈ B) :
    Profile V (f.val.base ⁻¹' D) (v ∘ f.val.base) ∧
    CkPshOn (base h) ∞ (v ∘ f.val.base) V ∧
    CkStrictOn (base h) ∞ (v ∘ f.val.base) ((V : Set R.space) \ f.val.base ⁻¹' D) := by
  refine ⟨⟨pull_levels p a.levels e,fun x hx => a.nonneg _ ((e x).mp hx),
    fun x hx => a.zero _ ((e x).mp hx)⟩,?_,?_⟩
  · exact Potentials.pull_joint h f
      (show CkPshOn (base k) ∞ v B from fun y hy => (CkStrictAt.split (s y hy)).2.2)
      (fun x hx => (e x).mp hx)
  exact fun x hx => pull_outside h k r b hx.2 (s _ ((e x).mp hx.1))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

