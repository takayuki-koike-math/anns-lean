module

public import Oka.SteinCartan

/-! The split square-zero thickening with structure sheaf O[ε]/(ε²). -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Dual
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable (A : Functions X)


abbrev Pair (U : Opens X) := TrivSqZeroExt (Coeff A.R U) (Coeff A.R U)

def cut (i : W ≤ U) : Pair A U →+* Pair A W where
  toFun a := ⟨ρ A.R i a.fst,ρ A.R i a.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    change ρ A.R i (a.fst * b.snd + a.snd * b.fst) =
      ρ A.R i a.fst * ρ A.R i b.snd + ρ A.R i a.snd * ρ A.R i b.fst
    rw [map_add,map_mul,map_mul]

def presheaf : TopCat.Presheaf RingCat (TopCat.of X) where
  obj U := RingCat.of (Pair A U.unop)
  map j := RingCat.ofHom (cut A j.unop.le)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    change cut A le_rfl x = x
    apply TrivSqZeroExt.ext <;> exact ρ_id _
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro x
    change cut A _ x = cut A j.unop.le (cut A i.unop.le x)
    apply TrivSqZeroExt.ext <;> exact (Transfer.rr j.unop.le i.unop.le _).symm

def ring : TopCat.Sheaf RingCat (TopCat.of X) :=
  ⟨presheaf A,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro I V s h
    let b (i : I) : Pair A (V i) := s i
    obtain ⟨u,hu,h₁⟩ := A.R.existsUnique_gluing V (fun i => (b i).fst)
      (fun i j => congrArg (fun z : Pair A (V i ⊓ V j) => z.fst) (h i j))
    obtain ⟨v,hv,h₂⟩ := A.R.existsUnique_gluing V (fun i => (b i).snd)
      (fun i j => congrArg (fun z : Pair A (V i ⊓ V j) => z.snd) (h i j))
    refine ⟨(show Pair A (iSup V) from ⟨u,v⟩),fun i => TrivSqZeroExt.ext (hu i) (hv i),?_⟩
    intro t ht
    let c : Pair A (iSup V) := t
    exact TrivSqZeroExt.ext
      (h₁ c.fst (fun i => congrArg (fun z : Pair A (V i) => z.fst) (ht i)))
      (h₂ c.snd (fun i => congrArg (fun z : Pair A (V i) => z.snd) (ht i)))⟩

abbrev proj (U : Opens X) : Pair A U →+* Coeff A.R U where
  toFun a := a.fst
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def reduction : ring A ⟶ A.R := ObjectProperty.homMk {
  app := fun U => RingCat.ofHom (proj A U.unop)
  naturality := by intro U W i; ext x; rfl }


def epsilon (U : Opens X) : Pair A U := ⟨0,1⟩

theorem square (a b : Pair A U) (ha : a.fst = 0) (hb : b.fst = 0) : a*b = 0 := by
  apply TrivSqZeroExt.ext
  · change a.fst * b.fst = 0
    rw [ha,zero_mul]
  · change a.fst * b.snd + a.snd * b.fst = 0
    rw [ha,hb,zero_mul,mul_zero,add_zero]

theorem nonzero (x : U) : epsilon A U ≠ 0 := by
  intro h
  have e : (1 : Coeff A.R U) = 0 := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero ((map_one (A.ev x)).symm.trans
    ((congrArg (A.ev x) e).trans (map_zero _)))

theorem multiple (b : Pair A U) (hb : b.fst = 0) :
    (TrivSqZeroExt.inl b.snd : Pair A U) * cut A (le_top (a := U)) (epsilon A ⊤) = b := by
  apply TrivSqZeroExt.ext
  · change b.snd * ρ A.R le_top 0 = b.fst
    rw [map_zero,mul_zero,hb]
  · change b.snd * ρ A.R le_top 1 + 0 * ρ A.R le_top 0 = b.snd
    rw [map_one,mul_one,zero_mul,add_zero]

theorem commute (a b : Pair A U) : a * b = b * a := by
  have h (s t : Coeff A.R U) : s*t = t*s := by
    apply A.ext
    intro x
    rw [map_mul,map_mul,mul_comm]
  apply TrivSqZeroExt.ext
  · exact h _ _
  · change a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst
    rw [h a.fst,h a.snd,add_comm]

def thickening : Thickening (ring A) A where
  π := reduction A
  comm := fun a b => commute A a b
  onto := by
    intro U a x hx
    exact ⟨U,le_rfl,hx,(TrivSqZeroExt.inl a : Pair A U),(ρ_id a).symm⟩
  finite := by
    intro p
    refine ⟨⊤,trivial,Unit,inferInstance,fun _ => epsilon A ⊤,fun _ => rfl,?_⟩
    intro W i b hb q hq
    let c : Pair A W := b
    refine ⟨W,le_rfl,hq,fun _ => (TrivSqZeroExt.inl c.snd : Pair A W),?_⟩
    rw [Fintype.sum_unique,ρ_id]
    exact multiple A c hb
  nil := by
    intro p
    refine ⟨⊤,trivial,2,?_⟩
    intro U i a ha W j b hb
    change ρ (ring A) j (ρ (ring A) i 1 * a) * b = 0
    rw [map_one,one_mul]
    apply square A _ _ _ hb
    exact (congrArg (ρ A.R j) ha).trans (map_zero _)

theorem cartan [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (H : IsStein A) {M : SheafOfModules.{0} (ring A)} (hm : Coherent (ring A) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  (thickening A).cartan H hm


abbrev first (U : Opens X) : Pair A U →+ Coeff A.R U := (proj A U).toAddMonoidHom
abbrev second (U : Opens X) : Pair A U →+ Coeff A.R U where
  toFun a := a.snd
  map_zero' := rfl
  map_add' _ _ := rfl

def row (s : I → Pair A U) : Bool → (I ⊕ I) → Coeff A.R U
  | false => Sum.elim (fun i => (s i).fst) (fun _ => 0)
  | true => Sum.elim (fun i => (s i).snd) (fun i => (s i).fst)

def join (a : (I ⊕ I) → Coeff A.R U) (i : I) : Pair A U :=
  ⟨a (.inl i),a (.inr i)⟩

variable [Fintype I]

theorem split_eq (s : I → Pair A U) (j : W ≤ U) (a : (I ⊕ I) → Coeff A.R W) :
    Transfer.Equation (SheafOfModules.unit (ring A)) s j (join A a) ↔
      ∀ k : Bool, Transfer.Equation A.unit (row A s k) j a := by
  let z (i : I) := join A a i * cut A j (s i)
  have e₁ : Transfer.Equation A.unit (row A s false) j a ↔
      first A W (∑ i, z i) = 0 := by
    change (∑ i, a i * ρ A.R j (row A s false i)) = 0 ↔ _
    rw [Fintype.sum_sum_type,map_sum]
    simp only [row,Sum.elim_inl,Sum.elim_inr,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    rfl
  have e₂ : Transfer.Equation A.unit (row A s true) j a ↔
      second A W (∑ i, z i) = 0 := by
    change (∑ i, a i * ρ A.R j (row A s true i)) = 0 ↔ _
    rw [Fintype.sum_sum_type,map_sum,← Finset.sum_add_distrib]
    rfl
  rw [Bool.forall_bool,e₁,e₂]
  change (∑ i, z i) = 0 ↔ _
  exact ⟨fun h => by rw [h,map_zero,map_zero]; exact ⟨rfl,rfl⟩,
    fun h => TrivSqZeroExt.ext h.1 h.2⟩

omit [Fintype I] in
theorem coherent (h : Coherent A.R A.unit) :
    Coherent (ring A) (SheafOfModules.unit (ring A)) := by
  refine ⟨SiteSections.unit_isFiniteType _,?_⟩
  intro U n φ
  apply kernel_of_solved
  intro p hp
  let s : Fin n → Pair A U := cols _ _ φ
  obtain ⟨V,j,hv,L,fl,g,hg,gen⟩ := solved_all A.unit h (row A s) p hp
  refine ⟨V,j,hv,L,fl,fun l => join A (g l),
    fun l => (split_eq A s j _).mpr (hg l),?_⟩
  intro W k a ha x hx
  let b : Fin n → Pair A W := a
  let t := Sum.elim (fun i => (b i).fst) (fun i => (b i).snd)
  obtain ⟨T,r,ht,c,hc⟩ := gen W k t ((split_eq A s _ t).mp ha) x hx
  refine ⟨T,r,ht,fun l => (TrivSqZeroExt.inl (c l) : Pair A T),?_⟩
  intro i
  let z (l : L) := (TrivSqZeroExt.inl (c l) : Pair A T) * cut A (r.trans k) (join A (g l) i)
  change (∑ l, z l) = cut A r (b i)
  apply TrivSqZeroExt.ext
  · change first A T (∑ l, z l) = _
    rw [map_sum]
    exact hc (.inl i)
  · change second A T (∑ l, z l) = _
    rw [map_sum]
    refine Eq.trans ?_ (hc (.inr i))
    apply Finset.sum_congr rfl
    intro l _
    change c l * ρ A.R _ (g l (.inr i)) + 0 * ρ A.R _ (g l (.inl i)) = _
    rw [zero_mul,add_zero]


omit [Fintype I] in
theorem vanish [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (H : IsStein A) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj (SheafOfModules.unit (ring A))).H q) :=
  (thickening A).theoremB H (coherent A H.structure_coherent) hq

end Oka.Stein.Dual
