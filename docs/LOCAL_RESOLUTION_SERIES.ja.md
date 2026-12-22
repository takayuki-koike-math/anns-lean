# III.2.72　特異集合の各連結成分がコンパクトな場合と複数の塔

[III.2.72 の適用範囲](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.LocalResolutionSeries
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open IdentityGluing.Neighbourhoods LocalBlowups
#check resolve_compact_components
#check desingularize_compact_components
#check essential_limit
#check two_not_one
#check iterSing_on
#check crossings_dimension
#check ResolvedIn.complete
```

## 連結成分ごとのコンパクト性から一つの塔へ

ANNS v1.2 p.442。被約複素空間 R で、特異集合の各連結成分がコンパクトとします。[この場合の非特異化](../ANNS/ChapterIII/LocalBlowCompactComponents.lean) `resolve_compact_components` には解消の仮定も次元の上限も不要です。結論 `Parallel.Resolved R` には自然数順の一つの塔、相対コンパクト開集合上の局所有限性、正則部分上の同型、特異集合の全逆像の単純正規交差性が含まれます。

1. 任意のコンパクト集合を一つの開近傍で包み、そこで有限解消を作ります。[Marked.CompactPart.finite_near](../ANNS/ChapterIII/SamuelNearFinite.lean) を使います。
2. 各成分に適用し、[component_iff](../ANNS/ChapterIII/TowerComponentCriterion.lean) の近傍条件を満たします。イデアルの主化には III.2.71 の [principalization_input](../ANNS/ChapterIII/MarkedPrincipalizationInput.lean) を使います。各成分で必要な長さに共通の上限は課しません。
3. [指定した射の比較](LOCAL_RESOLUTION_DIFFERENCE.ja.md) と同じ局所有限分解の定式化には `desingularize_compact_components` を使えます。

## 一つの塔では足りない場合

[二つの塔を必要とする例](../ANNS/ChapterIII/LocalBlowLimit.lean) は [自然数順の解消塔への反例](NATURAL_TOWER_COUNTEREXAMPLE.ja.md) と同じ曲面です。特異集合は連結で非コンパクトです。第二の塔を第一の塔の極限から始めると、二つ合わせて各相対コンパクト開集合の上で非自明な段が有限個になります。第一の塔を有限列に置き換えることはできません。

[Series π W n](../ANNS/ChapterIII/LocalBlowSeries.lean) は n+1 個の自然数順の塔を順に合成したものです。n = 0 なら一つ、n = 1 なら二つの塔に一致します。各段を「先行する塔の数、塔の中での番号」の組で記録し、[Series.complete](../ANNS/ChapterIII/LocalBlowSeriesFinite.lean) が同じ射の分解と全段を通じた局所有限性を与えます。

[正規交差の場合の枝数](../ANNS/ChapterIII/LocalBlowIterate.lean) は、特異集合を取り、そこからさらに n 回特異集合を取った集合が、局所枝が n+2 本以上ある点の集合に等しいことから読み取れます。[crossings_dimension](../ANNS/ChapterIII/LocalBlowBounded.lean) では、特異集合の中の解析的な例外集合 W の各連結成分がコンパクトで、W の外の特異点に正規交差表示があり局所次元が n 以下なら、n+1 個の塔で非特異化を得ます。`ResolvedIn.complete` は正則部分上の同型と局所有限性を含みます。一般の被約複素空間での存在や、この最後の構成の全逆像の単純正規交差性は別の課題です。

[利用例](../Examples/LocalResolutionSeries.lean) と [依存検査](../Verification/LocalResolutionSeriesAudit.lean) を収録。
