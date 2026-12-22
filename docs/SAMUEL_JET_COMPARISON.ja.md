# III.2.72　埋め込み次元の帰納と有限ジェットの比較

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelJetComparison
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
#check StrongLowering.lowers
#check StrongLowering.finite
#check Samuel.Axes.order_iff
#check Samuel.Axes.profile_eq
#check Samuel.Axes.normalized_leads
#check Samuel.finite_family
#check Samuel.window
#check Samuel.Axes.compare
```

ANNS v1.2 p.442 の注意 III.2.72。特異集合がコンパクトな被約複素空間については、[埋め込み次元の上界と中心の降下](EMBEDDING_DIMENSION_DESCENT.ja.md) に続いて、[上界に関する帰納](../ANNS/ChapterIII/MarkedLoweringFinite.lean) を行います。`StrongLowering.finite` は**条件付き**です。仮定 [StrongLowering](../ANNS/ChapterIII/MarkedLoweringBasic.lean) は、周囲の多様体上で両立する中心を選んで狭義変換を取り、指定したコンパクト集合上で位数 2 以上の部分を有限回で解消できるという主張です。

その構成に使う局所代数の結果は独立に利用できます。ネーター局所環、有限座標系と双対微分など、各補題の型にある仮定の下で次を示しました。

* [混合微分による判定](../ANNS/ChapterIII/SamuelFrameTest.lean) から [イデアルの位数とジェットの次元の対応](../ANNS/ChapterIII/SamuelJetOrder.lean) を得ます。
* [初項の図式による計数と補間](../ANNS/ChapterIII/SamuelDiagramCount.lean) により、指定された微分値をもつ元を選べます。
* [有限性](../ANNS/ChapterIII/SamuelCompactFamily.lean) と [比較に必要な有限次数](../ANNS/ChapterIII/SamuelCompactWindow.lean) を使えます。`Axes.compare` は指定された窓の中の一致から全次数での不等式を与えます。

[利用例](../Examples/SamuelJetComparison.lean) と [依存検査](../Verification/SamuelJetComparisonAudit.lean) を収めました。
