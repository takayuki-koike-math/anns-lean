# 正則はめ込みと Levi 葉の複素構造

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 pp.402–403 と Appendix の Mini-Exercise III.2.10 の解答を扱います。[利用例](../Examples/Immersions.lean) は `import ANNS.ChapterIII.Immersions` だけで実行できます。以下の宣言は `ANNS.ChapterIII.ComplexGeometry` の中にあります。

## III.2.9

`Atlas.ImmersionAt A B F x` は正則性と、点 x での座標微分の単射性を合わせた命題です。座標の次元は点によって変わっても構いません。

|使いたい条件|宣言|
|---|---|
|任意の許容座標で複素ヤコビ行列が列数と同じ階数をもつ|[Atlas.rank_test](../ANNS/ChapterIII/ImmersionTests.lean)|
|複素化した微分を (1,0) 部分に制限すると単射|[Atlas.type10_test](../ANNS/ChapterIII/ImmersionTests.lean)|
|純次元で実接写像を複素化し、J の固有空間で制限|[Atlas.Pure.complexified_test](../ANNS/ChapterIII/ImmersionTangent.lean)|
|局所正則左逆の存在|[Atlas.left_inverse_iff](../ANNS/ChapterIII/HolomorphicImmersion.lean)|
|源を縮めると正則埋め込み|[Atlas.Immersion.local_embedding](../ANNS/ChapterIII/LocalEmbedding.lean)|
|固有埋め込みの像が III.2.7 の複素部分多様体|[Atlas.ProperEmbedding.image](../ANNS/ChapterIII/EmbeddingEquations.lean)|
|元の多様体と像の双正則同型|[Atlas.ProperEmbedding.biholo](../ANNS/ChapterIII/EmbeddedImage.lean)|
|複素部分多様体の包含が固有正則埋め込み|[IsSubmanifold.proper_embedding](../ANNS/ChapterIII/ProperInclusion.lean)|

埋め込みの位相条件は `Topology.IsEmbedding` です。閉性が必要になるのは III.2.7 の意味で像を部分多様体と呼ぶ段階です。`Atlas.Embedding.proper_iff` が、埋め込みの固有性と像の閉性を結びます。

[局所方程式の構成](../ANNS/ChapterIII/ImageEquations.lean) では Oka 0.64.0 の `Oka.Stein.inverse_germ` を使います。座標表示 f の正則左逆 g を取り、微分 Dg を補う線形写像 P を選びます。方程式は Q(y) = P(y − f(g(y))) = 0 です。Dg の核上で DQ が全射となり、写像 y ↦ (P(y),g(y)) の局所単射性から Q(y) = 0 と y = f(g(y)) が近傍で同値になります。埋め込みの位相条件を使う `Atlas.Embedding.on_image` によってこの方程式が像全体を局所的に切り出すことを確かめます。

## Mini-Exercise III.2.10

本問は滑らかな実積分葉 L とそのはめ込み ι が与えられたところから始まります。L に周囲からの部分空間位相を要求しません。複素次元を n = m + 1 として、葉に複素次元 m の座標を入れます。

- [LeviLeaf.Integral.of_mfderiv](../ANNS/ChapterIII/LeafManifoldTangent.lean) で実多様体の仮定を渡せます。ι が滑らかで微分が単射、その像が局所定義関数に対する二つの実接方程式で与えられるという条件です。式 (102) と III.2.6 の J を用い、各点で一つの座標での条件から [他の座標での条件](../ANNS/ChapterIII/LeafCentered.lean) を導きます。
- (i) [mini_exercise_2_10_i](../ANNS/ChapterIII/LeafVelocity.lean) は偏微分が零でない成分 j を選び、`Fin.succAbove` で j 以外の座標を順序を保って並べた射影を返します。
- (ii) [mini_exercise_2_10_ii](../ANNS/ChapterIII/LeafHolomorphicGraph.lean) には微分の条件を満たす任意の複素線形射影を渡せます。実逆関数定理で滑らかな逆を作り、[式 (394)](../ANNS/ChapterIII/LeafGraph.lean) を微分し、J と可換な微分を得ます。[各成分の Cauchy–Riemann 方程式](../ANNS/ChapterIII/LeafCauchyRiemann.lean) から `theorem_1_18_i_iii` によって正則性を結論します。
- (iii) [Integral.mini_exercise_2_10_iii](../ANNS/ChapterIII/LeafAtlas.lean) がアトラス、純次元性、包含の正則はめ込み性、すべての選択との両立、自然性を与えます。[Integral.smooth_structure](../ANNS/ChapterIII/LeafSmooth.lean) は元の実構造と新しい実構造の間の恒等写像が両方向に滑らかであることを示します。

[LeviLeaves](../ANNS/ChapterIII/LeviLeaves.lean) は III.1.16 に基づく対合性、実階数 2n−2、n = 1 の連結葉の一点性も扱います。一般の Frobenius の定理による葉層の存在証明はこの範囲に含めていません。

[依存検査](../Verification/ImmersionsAudit.lean) では、(iii) の証明から実際に (i)・(ii) と座標変換の証明に到達できることも調べています。
