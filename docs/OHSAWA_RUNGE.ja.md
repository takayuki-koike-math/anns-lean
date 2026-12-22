# 大沢の Runge 型近似定理

ANNS v1.2 p. 537 の定理 III.2.194。[用例](../Examples/OhsawaRungeTheorem.lean) では複素次元 2 に適用します。[依存検査](../Verification/OhsawaRungeTheoremAudit.lean) と [Oka との対応表](OKA_CONNECTIONS.ja.md) を併せて参照できます。

```lean
import ANNS.ChapterIII.OhsawaRungeTheorem
open ANNS.ChapterIII.Ohsawa
#check theorem_2_194
#check transition_read
#check runge_compute
#check runge_inverse
#check divisor_approximation
```

## 主張の読み方

有効 Weil 因子 D の台の各点で [D] の曲率が全接方向に正定値であるとします。コンパクト Kähler 多様体上で `theorem_2_194` は `rungeMap hD b` の像が稠密であることを示します。純次元 n の場合を含み、連結性と D ≠ 0 は不要です。

* 始域は K_X ⊗ [D]^j の大域切断の直極限です。`transition_read` は遷移を標準切断の乗算と照合し、`sectionEquiv` は最高次形式の複素線形モデルと比較します。
* `runge_compute` は各段の切断を標準切断の j 乗で割ります。`runge_inverse` は補集合で掛け戻した値と元の切断の制限を比較します。
* 終域は台の補集合上の標準束の切断です。`uniformTopology` は正則座標での係数のコンパクト集合上一様収束を表します。`divisor_approximation` ではコンパクト集合と許容誤差を指定できます。

## 依存関係

Oka 担当の第111–119分冊を統合しました。III.2.195 の半正値版を使い、切り取り誤差の台での下界、重み付き L² 解、正則な差の平均値評価を順に適用します。コンパクトな X 上で解くので、補集合上の完備計量や III.2.196 の同型を入力しません。
