# III.2.72　コンパクト集合の近傍での対数的解消と共通の段数上界

[III.2.72 の適用範囲](RESOLUTION.ja.md) · [仮定と検証](ASSUMPTIONS.ja.md#desingularization-tower)

```lean
import ANNS.ChapterIII.CompactPartResolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
#check CompactPart.finite_near
#check CompactPart.finite_window
#check CompactPart.HasLog.formula
#check CompactPart.log_open
#check CompactPart.uniform_log
#check CompactPart.uniform_length
```

ANNS v1.2 p.442。被約複素空間 R と **任意のコンパクト集合 K** をとります。R やその特異集合がコンパクトである必要はありません。[利用例](../Examples/CompactPartResolution.lean) と [依存検査](../Verification/CompactPartResolutionAudit.lean) を収録しています。

* [有限解消](../ANNS/ChapterIII/SamuelNearFinite.lean) は K 全体を含む一つの開集合上で存在します。特異集合のイデアルを主化し、その全逆像を単純正規交差にします。`finite_window` は閉包がコンパクトな指定の開集合上で使えます。
* [開部分空間](../ANNS/ChapterIII/SamuelNearEnlarge.lean) については特異集合の像の閉包さえコンパクトなら、開部分空間全体を扱えます。
* [一様な段数](../ANNS/ChapterIII/SamuelNearUniform.lean) については K と正則部分をすべて含む開集合上で対数的解消を一つ選べます。特異集合の像が K に含まれる任意の開埋め込みに対し、その解消の引き戻しをとれます。段数上界 d も同じです。

[非特異化](../ANNS/ChapterIII/SamuelNearSmooth.lean) は指定された部分の埋め込み次元に関する帰納法で示します。各段で近傍を縮小し、[非特異化後の主化](../ANNS/ChapterIII/SamuelNearRefine.lean) に III.2.71 を使います。検査では `Marked.Samuel.strong_lowering` と `Marked.theorem_2_71` を参照し、[反例のある旧入力](NATURAL_TOWER_COUNTEREXAMPLE.ja.md) に依存しないことを確認します。

K を変えたときに各近傍上の解消が両立することは、上記の一様性からは従いません。[大域的な貼り合わせ](LOCAL_RESOLUTION_SNC.ja.md)には、各領域上の最終射の両立性が必要です。
