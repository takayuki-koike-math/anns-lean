module

public import Oka.CohomologyRowMapStrata
public import Oka.CohomologyRowRankFormulas

/-! Locally finite families of complexes with coherent terms and proper supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 96000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Block
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {τ : Type} {A B : τ → HomologicalComplex (SheafOfModules.{0} X.R) c}

theorem locally_finite_product {R : τ × ι → Set Y} :
    LocallyFinite R ↔ LocallyFinite (fun p => ⋃ r, R (p,r)) ∧
      ∀ p, LocallyFinite (fun r => R (p,r)) := by
  constructor
  · intro u
    refine ⟨fun y => ?_, fun p => u.comp_injective (g := fun r => (p,r)) (by simp [Function.Injective])⟩
    obtain ⟨V,a,d⟩ := u y
    refine ⟨V,a,(d.image Prod.fst).subset ?_⟩
    rintro p ⟨z,b,e⟩
    obtain ⟨r,h⟩ := mem_iUnion.mp b
    exact ⟨(p,r),⟨z,h,e⟩,rfl⟩
  · rintro ⟨u,v⟩ y
    obtain ⟨V,w,e⟩ := exists_compact_mem_nhds y
    have d := u.finite_nonempty_inter_compact w
    refine ⟨V,e,(d.biUnion (t := fun p => (fun r => (p,r)) '' {r | (R (p,r) ∩ V).Nonempty})
      (fun p _ => ((v p).finite_nonempty_inter_compact w).image _)).subset ?_⟩
    rintro ⟨p,r⟩ ⟨z,a,h⟩
    exact mem_iUnion₂.mpr ⟨p,⟨z,mem_iUnion.mpr ⟨r,a⟩,h⟩,r,⟨z,a,h⟩,rfl⟩

def region (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c) :=
  ⋃ r, projected f (K.X r)

structure ProperFamily (f : X ⟶ Y) (A : τ → HomologicalComplex (SheafOfModules.{0} X.R) c) :
    Prop where
  term : ∀ p, ProperTerms f (A p)
  locally_finite : LocallyFinite (fun p => region f (A p))

theorem ProperFamily.finite [Finite τ] (t : ∀ p, ProperTerms f (A p)) : ProperFamily f A :=
  ⟨t,locallyFinite_of_finite _⟩

theorem ProperFamily.flatten (t : ProperFamily f A) :
    LocallyFinite (fun e : τ × ι => projected f ((A e.1).X e.2)) :=
  locally_finite_product.mpr ⟨t.locally_finite,fun p => (t.term p).locally_finite⟩

theorem ProperFamily.of_flat (h : ∀ p r, ProperSupport f.base ((A p).X r))
    (m : ∀ p r, Coherent X.R ((A p).X r))
    (v : LocallyFinite (fun e : τ × ι => projected f ((A e.1).X e.2))) : ProperFamily f A :=
  ⟨fun p => ⟨h p,m p,(locally_finite_product.mp v).2 p⟩,(locally_finite_product.mp v).1⟩

theorem ProperFamily.pullback (t : ProperFamily f A) (s : IsPullback j g f k) :
    ProperFamily g (fun p => ((pull j).mapHomologicalComplex c).obj (A p)) :=
  of_flat (fun p => ((t.term p).pullback s).proper) (fun p => ((t.term p).pullback s).coherent)
    (locally_finite_pull s (fun e : τ × ι => (t.term e.1).coherent e.2) t.flatten)
end Oka.Grauert.AnalyticSpace.Cohomology.Row
