module

public import Oka.ThickComplex

/-! Acyclicity and termination of the nilpotent filtration on the relatively compact members of a finite cover. No bound on the nilpotence order on X is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Cech
variable {p : Y} (C : PairCover A f p) (T : Thickening R A)


def block : Set X := ⋃ i ∈ C.s, closure (C.small i : Set X)

theorem compact : IsCompact (block C) :=
  C.s.finite_toSet.isCompact_biUnion (fun i _ => C.compact i)

theorem inside (P : Opens Y) (t : Pick C.s.toList (n+1)) :
    (area C.small (pre f P) t : Set X) ⊆ block C := by
  obtain ⟨i,hi⟩ := indices_nonempty t
  have he : i ∈ C.s := by simpa using indices_sub t hi
  rw [area_eq]
  intro x hx
  exact mem_iUnion₂.mpr ⟨i,he,subset_closure ((show (indices t).inf C.small ≤ C.small i from
    Finset.inf_le hi) hx.2)⟩

theorem terminal (u : Lift T D g) (M : SheafOfModules.{0} R) :
    ∃ N : ℕ, ∀ q : ℕ, IsZero (CoverComplex.H u.σ (T.layer M N) C.small C.s.toList q) := by
  obtain ⟨N,hN⟩ := T.terminal M (compact C)
  refine ⟨N,fun q => ?_⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply ShortComplex.exact_of_isZero_X₂
  rw [IsZero.iff_id_eq_zero]
  ext V x
  exact funext fun t => (hN N le_rfl _ (inside C V.unop (n := q) t)).elim _ _

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

include T in
theorem acyclic (hM : Coherent R M) {K : Set X} (hk : IsCompact K)
    (h : (U : Set X) ⊆ K) (hs : SteinOpen A U) : Acyclic M U := by
  obtain ⟨N,hN⟩ := T.terminal M hk
  rintro (_|q) hq
  · omega
  have a (r k : ℕ) (he : N ≤ k+r) : Subsingleton (coho (T.layer M k) U (q+1)) := by
    induction r generalizing k with
    | zero =>
      apply Cartan.flasque_acyclic
      constructor
      intro V W i
      apply (AddCommGrpCat.epi_iff_surjective _).mpr
      intro t
      exact ⟨0,(hN k he (Open.up U W.unop) (fun _ hx => h (Open.up_le _ hx))).elim _ _⟩
    | succ r ih =>
      let E := (T.seq (T.layer M k)).map (Open.ab U)
      have e : E.ShortExact := Open.shortExact U (T.seq_exact _)
      have hl : Subsingleton (E.X₁.H (q+1)) := ih (k+1) (by omega)
      have hr : Subsingleton (E.X₃.H (q+1)) :=
        hs.acyclic (T.graded_coherent (T.layer_coherent hM k)) _ (by omega)
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := Sheaf.H.longSequence_exact₂ e x (hr.elim _ _)
      obtain ⟨b,rfl⟩ := Sheaf.H.longSequence_exact₂ e y (hr.elim _ _)
      rw [hl.elim a b]
  exact a N 0 (by omega)

variable [T2Space Y]
include T in
theorem leray (g : Map A B f) (hM : Coherent R M) (hs : SteinOpen B P) :
    Leray M C.small (pre f P) C.s.toList := by
  intro n t
  apply acyclic (T := T) hM (compact C) (inside C P t)
  rw [area_eq]
  exact (finite_stein _ C.smallStein _ (indices_nonempty t)).graph g hs

theorem exactSeq (u : Lift T D g) (b : Atlas B) (hM : Coherent R M) :
    (CoverComplex.sequence u.σ C.small C.s.toList (T.row M)).ShortExact := by
  apply CoverComplex.shortExact _ (T.row_exact M)
  intro V y hy
  obtain ⟨W,i,hy,h⟩ := b y V hy
  exact ⟨W,i,hy,leray (T := T) C g (T.part_coherent hM) h⟩

end Oka.Grauert.Layers
