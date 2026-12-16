module

public import ANNS.ChapterII.DerivedSquareRepresentative

/-! # ANNS II.3.49, II.3.74. Exact functors preserve the connecting morphism in cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]

variable (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (K : CochainComplex E ℕ)

variable {S : ShortComplex (CochainComplex E ℕ)} (hS : S.ShortExact)

abbrev mapRow (S : ShortComplex (CochainComplex E ℕ)) := S.map (P.mapHomologicalComplex _)

/-- Comparison of connecting maps with the actual exact-functor isomorphism.
In particular neither sequence is required to split termwise. -/
theorem map_boundary (i : ℕ) :
    (map_short P hS).δ i (i+1) rfl ≫ (classIso P S.X₁ (i+1)).hom =
    (classIso P S.X₃ i).hom ≫ P.map (hS.δ i (i+1) rfl) := by
  obtain ⟨Z,c,hc,b,a,hb,ha,he⟩ := lift_epi hS i
  have hc' : P.map c ≫ (applied P S.X₃).d i (i+1) = 0 :=
    (P.map_comp _ _).symm.trans ((congrArg P.map hc).trans (P.map_zero _ _))
  have hb' : P.map b ≫ (mapRow P S).g.f i = P.map c :=
    (P.map_comp _ _).symm.trans (congrArg P.map hb)
  have ha' : P.map a ≫ (mapRow P S).f.f (i+1) =
      P.map b ≫ (applied P S.X₂).d i (i+1) :=
    (P.map_comp _ _).symm.trans ((congrArg P.map ha).trans (P.map_comp _ _))
  have d := hS.δ_eq i (i+1) rfl c hc b hb a ha (i+1+1) (by simp)
  have d' := (map_short P hS).δ_eq i (i+1) rfl (P.map c) hc' (P.map b) hb'
    (P.map a) ha' (i+1+1) (by simp)
  let l := (applied P S.X₃).liftCycles (P.map c) (i+1) (by simp) hc'
  let x := l ≫ (applied P S.X₃).homologyπ i
  have hx : x ≫ (classIso P S.X₃ i).hom =
      P.map (S.X₃.liftCycles c (i+1) (by simp) hc ≫ S.X₃.homologyπ i) := by
    unfold x l
    rw [Category.assoc]
    exact lift_class P S.X₃ i c hc hc'
  have : Epi (x ≫ (classIso P S.X₃ i).hom) := by rw [hx]; infer_instance
  have : Epi x := by
    have e : (x ≫ (classIso P S.X₃ i).hom) ≫ (classIso P S.X₃ i).inv = x := by simp
    rw [← e]
    infer_instance
  rw [← cancel_epi x,← Category.assoc,← Category.assoc x (classIso P S.X₃ i).hom,hx,
    ← P.map_comp,Category.assoc _ (S.X₃.homologyπ i),d]
  unfold x l
  rw [Category.assoc _ _ ((map_short P hS).δ _ _ _)]
  exact (congrArg (fun f ↦ f ≫ (classIso P S.X₁ (i+1)).hom) d').trans
    ((Category.assoc _ _ _).trans (lift_class P S.X₁ _ _ _ _))

end ANNS.ChapterII.DerivedSquare
