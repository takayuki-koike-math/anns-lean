module

public import ANNSUedaBridge.FormalModuleRows
public import ANNSUedaBridge.FormalModuleInduced

/-! # ANNS IV.2.19. Local analytic generators for the submodule I^(n+1) M -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Powers
open Constraint
open scoped Pointwise

abbrev condition (J : DefiningIdeal R) (M : Sh R) (n : ℕ) (x : R.space) :=
  part (J.atPoint x) (At M x) n

theorem products {I K : Type} {A : Type} [CommRing A] {P : Type} [AddCommGroup P]
    [Module A P] (a : I → A) (s : K → P) :
    Ideal.span (Set.range a) • Submodule.span A (Set.range s) =
      Submodule.span A (Set.range fun z : I × K => a z.1 • s z.2) := by
  rw [Submodule.span_smul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,mem_range_self i,_,mem_range_self j,rfl⟩

theorem rows (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : LocallyFinitelyGenerated M) (n : ℕ) : FiniteRows (condition J M n) := by
  intro x
  obtain ⟨A,a,r,f,t⟩ := (powerIdeal J (n+1)).finite_iff.mp
    (coherent_power h hj (n+1)).1 x
  obtain ⟨B,b,k,s,g⟩ := hm x
  let e := (Fintype.equivFin (Fin r × Fin k)).symm
  let l : A ⊓ B ≤ A := inf_le_left
  let d : A ⊓ B ≤ B := inf_le_right
  let z (i : Fin r × Fin k) : Coherence.Sec M (A ⊓ B) :=
    R.space.presheaf.map (homOfLE l).op (f i.1) • Coherence.cut M d (s i.2)
  refine ⟨A ⊓ B,⟨a,b⟩,_,z ∘ e,?_⟩
  intro y u
  have w := t y (l u)
  rw [power_at] at w
  have v : Submodule.span (LocalRing R y) (Set.range fun j => atGerm M (d u) (s j)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    exact (Submodule.mem_span_range_iff_exists_fun _).mpr ((spans s).mp g y (d u) x)
  rw [condition,part,w,← v,generatedAt,products]
  apply congrArg (Submodule.span _)
  refine Eq.trans ?_ (e.surjective.range_comp (fun i => atGerm M u (z i))).symm
  apply congrArg Set.range
  funext i
  refine Eq.trans ?_ (atGerm_smul u (R.space.presheaf.map (homOfLE l).op (f i.1))
    (Coherence.cut M d (s i.2))).symm
  rw [germAt_res,atGerm_cut]

abbrev obj (J : DefiningIdeal R) (M : Sh R) (n : ℕ) : Sh R := Constraint.obj (condition J M n)
abbrev inc (J : DefiningIdeal R) (M : Sh R) (n : ℕ) : obj J M n ⟶ M :=
  Constraint.inc (condition J M n)

theorem coherent (h : IsComplexSpace R) (hj : J.IsCoherent) (k : Coherent M) (n : ℕ) :
    Coherent (obj J M n) := (rows h hj k.1 n).coherent k

theorem image (h : IsComplexSpace R) (hj : J.IsCoherent) (k : Coherent M)
    (n : ℕ) (x : R.space) :
    LinearMap.range (atMap (inc J M n) x) = part (J.atPoint x) (At M x) n :=
  Constraint.range _ (rows h hj k.1 n).locality x

theorem near (h : IsComplexSpace R) (hj : J.IsCoherent) (k : Coherent M)
    (b : x ∈ B) (s : Coherence.Sec M B)
    (e : atGerm M b s ∈ part (J.atPoint x) (At M x) n) :
    ∀ᶠ y in 𝓝 x, ∀ u : y ∈ B, atGerm M u s ∈ part (J.atPoint y) (At M y) n :=
  (rows h hj k.1 n).locality.near b s e
end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
