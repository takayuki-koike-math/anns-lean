# Hartogs 図形と球の延長定理

ANNS v1.2 の例 III.2.147 とその直後の Kugelsatz（pp. 492–493）を扱います。[用例](../Examples/HartogsExtension.lean) と [依存検査](../Verification/HartogsExtensionAudit.lean) を収録しています。

```lean
import ANNS.ChapterIII.HartogsExtension
open ANNS.ChapterIII.Hartogs.Figure
#check example_2_147
#check example_2_147_sections
#check kugelsatz
#check kugelsatz_sections
#check spherical_shell
#check removable
```

## 例 III.2.147

* `figure r s` は細い直積円板と、外側の環状部分の合併です。`example_2_147` は許される全半径に対する円周積分表示、元の関数との一致、双円板上の一意性を同時に返します。仮定は 0 < r < 1、s < 1 です。原文の 0 < s は不要です。
* `contour_analytic` では Oka の `Families.lift`、Cauchy 核の正則性、円周積分の連続線形性を使います。`annulus` は mathlib の円環での積分公式から半径の独立性を導きます。細い部分で Cauchy の積分公式を使い、水平断面の恒等定理で全域に戻します。
* `example_2_147_sections` は大域切断の制限の環同型です。逆写像で延長でき、切断の値は `read_value` と `read_restrict` で比較できます。

## 球と孤立特異点

`euclideanBall c R` は座標の絶対値の二乗和で定義したユークリッド球です。`kugelsatz` では n ≥ 2、R > 0、球に含まれるコンパクト集合 K、補集合の連結性を仮定します。原文のコホモロジーを経る証明とは別に、K を含む小さい閉球の外側で各ファイバーの積分半径を局所的に固定し、半径の独立性と恒等定理で延長しました。非コンパクトの場合の Serre 双対性への仮定は使いません。

`spherical_shell` は極座標による球殻の連結性も証明します。`isolated` は内半径を零とした場合です。`removable` は一点を除いた近傍で正則な芽をその点まで延長します。関数の有界性は仮定しません。
