# 双正則座標変換と式 (125)–(128)

ANNS v1.2 の pp.373–375 に対応します。まとめて使うときは `import ANNS.ChapterIII.CoordinateInvariance`、個別に使うときは `python3 scripts/lookup.py 'III.1.(125)' --lean --limit 3` で入口を確認できます。[利用例](../Examples/CoordinateInvariance.lean) と [証明の依存検査](../Verification/CoordinateInvarianceAudit.lean) は実行できる Lean ファイルです。以下の名前では `ANNS.ChapterIII.` を省きます。

## 何を引き戻すか

| 対象 | 作用素と定理 | 仮定 |
|---|---|---|
| 滑らかな形式 | `Bidegree.Substitution.pullForm`、`Substitution.formula_125` | 開集合を開集合に移す正則写像。異なる次元にも対応 |
| コンパクト台つき形式 | `Bidegree.pullTest`、`formula_125_tests` | 双正則写像 |
| カレント | `Bidegree.pullCurrent`、`formula_125_currents` | 同じ周囲次元の開集合間の双正則写像 |
| 実 (1,1) 形式 | `NormalCoordinates.formula_126`、`metric_invariants` | 点での Hermite 性と座標変換 |
| 複素 Hessian | `Levi.formula_127`、`NormalCoordinates.hessian_invariants` | 合成する関数は実 C² 級、座標写像は正則。慣性指数は実数値関数と双正則写像 |
| 超曲面 | `Hypersurface.formula_128`、`chart_invariants`、`leviFlat_iff` | 実 C² 級の定義関数。正負の指数を比較するときだけ同じ側の符号規約を使う |

`U : Opens (H n)` と `V : Opens (H m)` に対し、`Biholomorphic F G U V` の `F` が順写像、`G` が逆写像です。開集合外での二つの関数の値は任意です。`Bidegree.from_chart h` から順写像の `Substitution` を得ます。双次数、共役、半正値性の保存はそれぞれ `pullForm_iff`、`Substitution.pullForm_bar`、`form_positivity_iff` です。

## テスト形式とカレント

`Bidegree.Field M n` の係数に `Scalar U`、`Test U`、`Current U` を入れます。補集合の添字を付けたテストで各係数を取り出す `read_density` は mathlib の外積代数の基底の積を使います。正の体積形式の係数を 1 に正規化し、`action` でカレントとテスト形式をペアにします。任意のカレントについて原文の式は次のようになります。

```lean
import ANNS.ChapterIII.CurrentPull
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent TopologicalSpace
open ANNS.ChapterIII.Bidegree

example {n : ℕ} {U V : Opens (H n)} {F G : H n → H n}
    (h : Biholomorphic F G U V) (T : Bidegree.Field (Current V) n)
    (η : Bidegree.Field (Test U) n) :
    action U (pullCurrent h T) η = action V T (pullTest h.symm η) :=
  pullCurrent_action h T η
```

係数は実際に mathlib のテスト関数の強双対の元です。`Transport.testLM_continuous` は固定台ごとの支持集合と点評価から連続性を得ます。逆写像のヤコビアンの絶対値二乗は `Transport.inverse_jacobian` に現れます。微分の転置の符号は双次数 (p,q) で (−1)^(p+q+1) です。`action_derivative` と `formula_125_tests` からカレントの場合を導き、全次数に戻します。

`semipositive_current_iff` は III.1.5 の係数行列の定義にそのまま適用できます。`pullCoeffs` は式 (94) の位相因子を含めて係数を復元します。`rowTest_pull` は点ごとに変化する滑らかな試験行列を引き戻し、`IsPositiveMeasure.transport` は測度を開集合内に制限してから移します。測度に境界での有限性や密度関数の存在を仮定していません。

## 行列と Levi 形式

第一変数を複素線形とし、係数は Jᵀ A conj(J) です。`Bidegree.back_oneOne`、`realize11_back` が外積代数、行列、実接空間上の連続交代形式を照合します。`NormalCoordinates.closed_pull_iff` は mathlib の `extDeriv_pullback` を使います。

`Sylvester.congruence` は III.1.8 の対角化と正の座標への射影を使い、任意の可逆な線形写像に対して正・負・零の指数を比較します。固有値の数値を保存するという主張は含みません。`Hypersurface.gram_transition` の行列も一般にはユニタリとは限りません。ランクの比較には III.1.13、向きつきの比較には Mini-Exercise III.1.12(iv) を使います。`NormalCoordinates.unitary_chart`、`coordinates_closed`、`adapted_chart` は III.1.8、9、14 の座標を同じ双正則写像の定義で与えます。

この範囲には追加の外部入力がありません。
