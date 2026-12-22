# III.2.72　導関数の列の近似と約分

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelTaylorApprox
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
#check Axes.push_series
#check Axes.source_approx_shifts
#check Axes.pivot_data
#check PivotData.source
#check Axes.leading_mul
#check Axes.cancel_order
#check Axes.cancel_approx
```

ANNS v1.2 p.442 の注意 III.2.72。[有限解消の局所条件](SAMUEL_PERSISTENCE.ja.md) を調べるため、導関数の列の[単項式倍](../ANNS/ChapterIII/SamuelShiftTaylor.lean)と、極大イデアルによる重みを使った[近似](../ANNS/ChapterIII/SamuelApproxClosure.lean)を扱います。

* 先頭位置ごとの代表が得られれば[それらの単項式倍で任意精度に近似](../ANNS/ChapterIII/SamuelBasisApprox.lean)できます。有限段の判定条件 `Window` から、[規格化列と打ち切りを超える単項式倍](../ANNS/ChapterIII/SamuelPivotSource.lean)による同様の表示を得ます。
* 複素数を係数体とする局所座標系で[積の先頭項と位数](../ANNS/ChapterIII/SamuelHeadOrder.lean)を計算し、被近似列と部分加群に共通の零でない因子を掛けて近似ができれば、[その因子を除いても近似ができる](../ANNS/ChapterIII/SamuelHeadApprox.lean)ことを示します。

[利用例](../Examples/SamuelTaylorApprox.lean) と [依存検査](../Verification/SamuelTaylorApproxAudit.lean) を収めました。この近似は[定数項の評価](SAMUEL_CONSTANT_GAIN.ja.md)と[有限解消](SAMUEL_COMPACT_RESOLUTION.ja.md)に使います。
