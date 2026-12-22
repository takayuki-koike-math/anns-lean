# Formal complex spaces and pluriharmonic primitives

[日本語](FORMAL_SPACES.ja.md) · [Formal spaces](#formal-spaces) · [Completion](#completion) · [Pluriharmonic primitives](#primitives) · [Build and reuse](../README.md#build-and-reuse)

Every complex space is a formal complex space, including a nonreduced one. To use this result in Lean, pass a proof of `IsComplexSpace R` to `Intrinsic.example_2_9`. For completion along the zero set of a coherent ideal, see [the scope of IV.2.18](#completion).

<a id="formal-spaces"></a>

## IV.2.7–9 and IV.2.11 · Formal complex spaces

[ANNS pp. 610–611](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=628) · [Lean examples](../Examples/FormalSpaces.lean)

```lean
import ANNSUedaBridge.FormalSpaceCofinal

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change

#check Intrinsic.IsFormal
#check Intrinsic.sheaf_criterion
#check Intrinsic.stage
#check Intrinsic.example_2_9
#check Intrinsic.definition_2_11
#check Intrinsic.fullyFaithful
```

**IV.2.7.** In a complex locally ringed space $X$, let $\mathfrak n_X$ be the ideal of sections whose value in the residue field at every point of their domain is zero. The [definition](../ANNSUedaBridge/FormalSpaceDefinition.lean) and the [sheaf criterion](../ANNSUedaBridge/FormalSpaceLimit.lean) give two conditions for $X$ to be formal.

1. Each intrinsic thickening $X^{(m)}$ with structure sheaf $\mathcal O_X/\mathfrak n_X^{m+1}$ is a complex space.
2. The natural map $\mathcal O_X \to \varprojlim_m \mathcal O_X/\mathfrak n_X^{m+1}$ is an isomorphism of sheaves.

**IV.2.8.** `Intrinsic.stage R m` gives the space at order $m$. The zeroth stage is reduced. This entry covers the notation for the space and its structure sheaf. It omits the truncation of an arbitrary module and the convention for Stein spaces.

**IV.2.9.** On a complex space, $\mathfrak n_X$ is the coherent nilradical. Some power vanishes near each point, so the system stabilizes locally. [The proof](../ANNSUedaBridge/FormalSpaceFull.lean) allows the exponent to vary with the neighborhood.

**IV.2.11.** [`Intrinsic.FCS`](../ANNSUedaBridge/FormalSpaceCategory.lean) is the full subcategory of formal complex spaces in `LocRingSpC`. The embedding `Intrinsic.embed` of complex spaces is fully faithful. The functor `Intrinsic.thicken m` takes a morphism to the induced holomorphic map at order $m$. For $i\le m$, `Intrinsic.transition` gives compatible maps from stage $i$ to stage $m$.

<a id="completion"></a>

## IV.2.18 · Completion along a coherent ideal

[ANNS pp. 614–615](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=632) · [Lean examples](../Examples/FormalSpaces.lean) · [Finite jets and stalks](JET_LIMIT.md)

Let $J$ be a coherent ideal on a complex space $X$, and write $j:Z\hookrightarrow X$ for the inclusion of the support of $\mathcal O_X/J$. On $Z$ take the sheaf

$$
\widehat{\mathcal O}_{X,J}=\varprojlim_n j^{-1}(\mathcal O_X/J^{n+1}).
$$

**Partial coverage.** [`FormalSpace.object`](../ANNSUedaBridge/FormalSpaceResidue.lean) gives a complex locally ringed space with this sheaf. The canonical morphism `inclusionMap` to $X$ induces an injection $\mathcal O_{X,p}\hookrightarrow(\widehat{\mathcal O}_{X,J})_p$ at every $p\in Z$. The general proof that this completion satisfies both conditions of [IV.2.7](#formal-spaces) is outside the present entry.

```lean
import ANNSUedaBridge.FormalSpaceCofinal

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace

#check inclusion_injective
#check projectMap_closed
#check projectMap_over
#check intrinsic_radical
#check intrinsic_near
#check intrinsic_eq_ker
```

- Each finite thickening defined by $J^{n+1}$ [embeds as a closed subspace](../ANNSUedaBridge/FormalSpaceClosedJets.lean) of the completion. The embeddings [commute with the transition maps](../ANNSUedaBridge/FormalSpaceCocone.lean) and [recover the maps to $X$](../ANNSUedaBridge/FormalSpaceFiniteOver.lean).
- Let $K_{n,p}$ be the kernel of reduction to stage $n$ on the completed stalk. The [intrinsic vanishing ideal](../ANNSUedaBridge/FormalSpaceRadical.lean) there is $\sqrt{K_{n,p}}$. For fixed $n$, some power of the intrinsic ideal lies in the reduction kernel. [The exponent can be chosen uniformly near $p$](../ANNSUedaBridge/FormalSpaceCofinal.lean). If $J_p$ is radical, the intrinsic ideal at $p$ equals $K_{0,p}$.

The target of `inclusion_injective` is the **stalk of the completed sheaf**. Passing from that stalk to the completion of the local ring is a second map. [IV.2.20](JET_LIMIT.md) shows how the second map can fail to be surjective.

<a id="primitives"></a>

## V.4.7–8 · Pluriharmonic primitives

[ANNS pp. 728–730](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746) · [Lean examples](../Examples/UedaPrimitives.lean) · [Ueda theory](UEDA.md)

These lemmas occur in the proof of Ueda’s finite type theorem. Their Lean names remain in the Chapter III namespace. Search by `V.4.7` or `V.4.8` to find the corresponding declarations.

```lean
import ANNS.ChapterIII.FlatLinePrimitive
import ANNS.ChapterIII.JetPrimitive

#check ANNS.ChapterIII.FlatPrimitive.lemma_4_7
#check ANNS.ChapterIII.NormalJet.Patches.lemma_4_8
#check ANNS.ChapterIII.NormalJet.Patches.lemma_4_8_prescribed
```

**V.4.7.** On a compact Kähler manifold with a unitary flat holomorphic line bundle, choose an open cover subordinate to the flat frames. Given a holomorphic Čech 1-cocycle $a$, [`lemma_4_7`](../ANNS/ChapterIII/FlatLinePrimitive.lean) supplies pluriharmonic functions $h_i$ with $\rho_{ij}h_j-h_i=a_{ij}$ in frame $i$. The first example extracts this identity and smoothness from `Primitive`.

**V.4.8.** Let the center be a smooth compact Kähler hypersurface. Choose adapted product coordinates, defining functions of order $\mu$ with unitary transitions and unitary flat coefficients. For $0\le k\le\mu$, suppose the coboundary of a holomorphic 1-cochain $a$ vanishes to normal order at least $k+1$. [`lemma_4_8`](../ANNS/ChapterIII/JetPrimitive.lean) gives the polynomial in (366),

$$
h_i(z_i,w_i)=\sum_{p+q\le k} c_{i,p,q}(z_i)\,w_i^p\,\overline{w_i}^{\,q},
$$

with pluriharmonic coefficients. The error $a-\delta h$ is $O(|w_i|^{k+1})$ near each compact subset of an overlap on the center. If you already have a pluriharmonic primitive on the center, use `lemma_4_8_prescribed` to keep it as the constant term. The second example reads off `Conclusion.prescribed` and `Conclusion.bound`.
