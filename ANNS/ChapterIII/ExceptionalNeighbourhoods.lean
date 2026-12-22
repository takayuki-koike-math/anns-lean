module

public import ANNS.ChapterIII.ExceptionalContraction
public import ANNS.ChapterIII.SteinFiniteSet

/-! # ANNS III.2.186–187. Cofinal neighbourhoods with Stein target and finite cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Contraction SteinFactorization
variable {f : R ⟶ T} {A B Z : Set R.space} {U V : Opens R.space}
variable (h : IsComplexSpace R)

/-- Forster's criterion transferred to the original space and the given structure sheaf. -/
theorem native_stein (X : Oka.Grauert.AnalyticSpace) (s : Oka.Stein.IsStein X.A) :
    SteinSpace (OkaSpace.object X) := by
  obtain ⟨u,v⟩ := (Oka.Grauert.Forster.stein_iff X).mp s
  have e (a : Oka.Transfer.Coeff X.R ⊤) (x : X) :
      (OkaSpace.object X).value (U := ⊤) ⟨x,trivial⟩ a = Oka.Grauert.Forster.value a x :=
    OkaSpace.section_value X _ a
  constructor
  · intro L k
    have b : HolomorphicHull (OkaSpace.object X) L = Oka.Grauert.Forster.hull X L := by
      ext x
      exact forall_congr' fun a => forall_congr' fun r =>
        imp_congr (forall_congr' fun y => imp_congr_right fun _ =>
          by rw [e a y]) (by rw [e a x])
    rw [b]
    exact u L k
  · intro x y n
    obtain ⟨a,i⟩ := v x y n
    exact ⟨a,by rwa [e a x,e a y]⟩

include h in
theorem stein_near (d : A.Finite) (l : A ⊆ V) :
    ∃ W : Opens R.space, W ≤ V ∧ A ⊆ W ∧ SteinSpace (R.restrict W) := by
  let X := OkaSpace.analytic h
  obtain ⟨W,i,t,s⟩ := ProjectionCharts.finite_stein (X := X) (U := V) d l
  exact ⟨W,i,t,native_stein (Oka.Grauert.AnalyticSpace.OpenPart.space (X := X) W) s⟩

namespace Contracts
variable (p : Contracts f A)
include p

/-- The inverse images of small target neighbourhoods are cofinal. -/
theorem small_target (l : A ⊆ V) :
    ∃ W : Opens T.space, (f.val.base '' A : Set T.space) ⊆ W ∧
      (Opens.map f.val.base).obj W ≤ V ∧ SteinSpace (T.restrict W) := by
  let G : Opens T.space :=
    ⟨(f.val.base '' (V : Set R.space)ᶜ)ᶜ,
      (p.proper.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have e : (f.val.base '' A : Set T.space) ⊆ G := by
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,u⟩
    exact hz (l (p.saturated.le (show z ∈ f.val.base ⁻¹' (f.val.base '' A) from ⟨x,hx,u.symm⟩)))
  obtain ⟨W,i,a,b⟩ := stein_near p.complex p.finite e
  exact ⟨W,a,fun x hx => Classical.byContradiction fun n => i hx ⟨x,n,rfl⟩,b⟩

include h in
theorem cofinal (l : A ⊆ V) :
    ∃ U : Opens R.space, U ≤ V ∧ A ⊆ U ∧
      ∀ q : ℕ, 0 < q → FiniteDegree (R.restrict U) q := by
  obtain ⟨W,i,u,s⟩ := p.small_target l
  let U : Opens R.space := (Opens.map f.val.base).obj W
  have e : ∀ x, x ∈ U ↔ f.val.base x ∈ W := fun _ => Iff.rfl
  let g := restrictTo h p.complex f U W e
  have r : IsProperMap g.val.base :=
    (onOpens_projection (OkaSpace.holomorphic h p.complex f) U W e (p.projection h)).proper
  refine ⟨U,u,fun x hx => i (mem_image_of_mem _ hx),
    (criterion (open_complex h U) (open_complex p.complex W) s g r).mpr ?_⟩
  apply Set.Finite.of_finite_image (f := fun y : W => y.val) _ Subtype.val_injective.injOn
  apply p.finite.subset
  rintro _ ⟨y,t,rfl⟩
  exact Classical.byContradiction fun n =>
    t (restricted_finite h p.complex f U W e (y := y) (p.off y.val n).finite)

include h in
theorem basis : Basis R A := by
  intro V l
  obtain ⟨U,i,u,t⟩ := p.cofinal h l
  exact ⟨U,i,u,t 1 Nat.one_pos⟩
end Contracts

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

