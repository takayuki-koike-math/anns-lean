module

public import ANNS.ChapterIII.SteinSublevels
public import ANNS.ChapterIII.RossiRestriction

/-! # ANNS III.2.188. Rossi's map on small sublevels of the exhaustion constructed in III.2.185 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Plurisubharmonic Plurisubharmonic.Space Potentials
open scoped Topology ContDiff
variable {U V : Opens R.space} {Z : Set R.space} {D : Set T.space}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) {f : R ⟶ T}
open ComplexTangent
variable {n : ℕ}
open Contraction

/-- Work with arbitrary coherent sheaves on the actual open subspace,
    including the restrictions of sheaves defined near its closure. -/
def RossiOn (h : IsComplexSpace R) (Z : Set R.space) (V : Opens R.space) : Prop :=
  ∀ {M : SheafOfModules.{0} (structureSheaf (R.restrict V))}, Coherent M →
    ∀ {q : ℕ}, 0 < q → ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (Rossi.restriction (open_complex h V) (Subtype.val ⁻¹' Z) M μ q)

theorem Outside.injective (a : Outside f D) :
    InjOn f.val.base (f.val.base ⁻¹' D)ᶜ := by
  obtain ⟨V,W,l,_,e,b⟩ := a
  rw [← l]
  have r (x : V) : ((underlyingHomeo e) x).val = f.val.base x.val :=
    congrArg (fun g : R.restrict V ⟶ T => g.val.base x) b
  intro x hx y hy m
  have i := (underlyingHomeo e).injective (a₁ := (⟨x,hx⟩ : V)) (a₂ := (⟨y,hy⟩ : V))
    (Subtype.ext ((r ⟨x,hx⟩).trans (m.trans (r ⟨y,hy⟩).symm)))
  exact congrArg Subtype.val i

/-- Restrict an arbitrary proper map to a saturated pair of open sets.
    No connectedness or hypothesis on the structure sheaf map is required. -/
theorem proper_restriction (p : IsProperMap f.val.base) {W : Opens T.space}
    (e : ∀ x, x ∈ V ↔ f.val.base x ∈ W) :
    IsProperMap (restrictTo h k f V W e).val.base := by
  have b : V = (Opens.map f.val.base).obj W := SetLike.ext e
  subst V
  let V := (Opens.map f.val.base).obj W
  have t : ⇑(restrictTo h k f V W e).val.base = (W : Set T.space).restrictPreimage f.val.base :=
    funext fun x => Subtype.ext (restrictTo_apply h k f V W e x)
  rw [t]
  exact p.restrictPreimage _

include k in
/-- Relative form of (223), including a finite number of exceptional fibres.
    The only Stein condition is imposed on the chosen open of the base. -/
theorem rossi_over (p : IsProperMap f.val.base) (d : D.Finite)
    (b : ∀ y ∉ D, (f.val.base ⁻¹' {y}).Finite) {W : Opens T.space}
    (e : ∀ x, x ∈ V ↔ f.val.base x ∈ W) (s : SteinSpace (T.restrict W)) :
    RossiOn h (f.val.base ⁻¹' D) V := by
  let g := restrictTo h k f V W e
  let E : Set W := Subtype.val ⁻¹' D
  have l : E.Finite := d.preimage Subtype.val_injective.injOn
  have w (y : W) (hy : y ∉ E) : (g.val.base ⁻¹' {y}).Finite :=
    restricted_finite h k f V W e (y := y) (b y.val hy)
  have j : Subtype.val ⁻¹' (f.val.base ⁻¹' D) = g.val.base ⁻¹' E := by
    ext x
    change f.val.base x.val ∈ D ↔ (g.val.base x).val ∈ D
    rw [show (g.val.base x).val = f.val.base x.val from restrictTo_apply h k f V W e x]
  intro M m q hq
  rw [j]
  exact Rossi.injective (open_complex h V) (open_complex k W) s g
    (proper_restriction h k p e) l w m hq

include k in
theorem rossi_levels (p : IsProperMap f.val.base) (d : D.Finite)
    (b : ∀ y ∉ D, (f.val.base ⁻¹' {y}).Finite)
    {w : T.space → ℝ} (g : Normalized k D w) (q : ∀ y ∈ D, QuadraticAt (base k) w y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      RossiOn h (f.val.base ⁻¹' D) (sublevel (g.continuous.comp p.continuous) ε) := by
  obtain ⟨δ,u,t⟩ := g.stein_levels d q
  exact ⟨δ,u,fun ε i j => rossi_over h k p d b (fun _ => Iff.rfl) (t ε i j)⟩

/-- The same function works for *all* open neighbourhoods, sufficiently
    small positive levels, coherent sheaves and positive degrees. -/
def RossiBasis (h : IsComplexSpace R) (Z : Set R.space) : Prop :=
  ∃ v : R.space → ℝ, ∃ a : Normalized h Z v,
    ∀ V : Opens R.space, Z ⊆ (V : Set R.space) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        Z ⊆ {x | v x < ε} ∧ IsCompact (closure {x | v x < ε}) ∧
        closure {x | v x < ε} ⊆ V ∧ RossiOn h Z (sublevel a.continuous ε)

theorem rossi_basis (r : Reduced R) (u : StronglyOneComplete k)
    (p : IsProperMap f.val.base) (d : D.Finite) (a : Outside f D) :
    RossiBasis h (f.val.base ⁻¹' D) := by
  obtain ⟨w,g,_,q,t⟩ := quadratic_exhaustion h k r u p d a
  have b (y) (hy : y ∉ D) : (f.val.base ⁻¹' {y}).Finite := by
    apply Set.Subsingleton.finite
    intro x hx z hz
    change f.val.base x = y at hx
    change f.val.base z = y at hz
    exact a.injective (show f.val.base x ∉ D by rwa [hx]) (show f.val.base z ∉ D by rwa [hz])
      (hx.trans hz.symm)
  obtain ⟨δ,i,l⟩ := rossi_levels h k p d b g q
  refine ⟨_,t,fun V e => ?_⟩
  obtain ⟨η,j,m⟩ := t.fundamental e
  refine ⟨min δ η,lt_min i j,fun ε c z => ?_⟩
  obtain ⟨v,n,o⟩ := m ε c (le_min_iff.mp z).2
  exact ⟨v,n,o,l ε c (le_min_iff.mp z).1⟩

theorem contracted_basis (r : Reduced R) (p : IsContraction f)
    (u : StronglyOneComplete p.complex) :
    RossiBasis h (exceptional f) :=
  rossi_basis h p.complex r u p.proper p.finite ⟨p.exterior,p.ordinary,rfl,rfl,p.outside h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

