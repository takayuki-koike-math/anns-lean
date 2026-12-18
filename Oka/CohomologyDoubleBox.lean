module

public import Oka.CohomologyDoubleBounds
public import Oka.CohomologyDoubleEuler

/-! A single finite rectangular bound for all tridegrees over a compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 72000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {K : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {P : Finset τ} {R : Finset ι} {Q : Finset ℕ}
variable {u : τ → ℤ} {w : ι → ℤ}
variable {h : τ → ι → ℕ → ℕ}

def Fits (P : Finset τ) (R : Finset ι) (Q : Finset ℕ) (h : τ → ι → ℕ → ℕ) :=
  ∀ p r q, h p r q ≠ 0 → p ∈ P ∧ r ∈ R ∧ q ∈ Q

def terms (f : X ⟶ Y) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d)
    (y : Y) (p : τ) (r : ι) (q : ℕ) := dimension f ((A.X p).X r) q y

theorem Fits.sizes_fit (t : ProperFamily f A.X) (e : Fits P R Q (terms f A y)) :
    Fits P R Q (sizes f A y) :=
  fun p r q a => e p r q (fun b => a (Nat.eq_zero_of_le_zero ((sizes_le t y p r q).trans_eq b)))

theorem compact_box (t : ProperFamily f A.X) {U : Set Y} (e : IsCompact U) :
    ∃ (P : Finset τ) (R : Finset ι) (Q : Finset ℕ), ∀ y ∈ U, Fits P R Q (terms f A y) := by
  let d := t.active_compact e
  refine ⟨(d.image Prod.fst).toFinset,(d.image (fun a => a.2.1)).toFinset,
    (d.image (fun a => a.2.2)).toFinset,?_⟩
  intro y k p r q b
  have a : (p,r,q) ∈ ⋃ z ∈ U, {x : τ × ι × ℕ | x.2 ∈ active f (A.X x.1) z} :=
    mem_iUnion₂.mpr ⟨y,k,b⟩
  exact ⟨(Set.Finite.mem_toFinset _).mpr ⟨_,a,rfl⟩,(Set.Finite.mem_toFinset _).mpr ⟨_,a,rfl⟩,
    (Set.Finite.mem_toFinset _).mpr ⟨_,a,rfl⟩⟩

theorem local_box (t : ProperFamily f A.X) (y : Y) :
    ∃ (P : Finset τ) (R : Finset ι) (Q : Finset ℕ), ∀ᶠ z in 𝓝 y, Fits P R Q (terms f A z) := by
  obtain ⟨U,c,e⟩ := exists_compact_mem_nhds y
  obtain ⟨P,R,Q,h⟩ := compact_box t c
  exact ⟨P,R,Q,Filter.mem_of_superset e h⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Double
