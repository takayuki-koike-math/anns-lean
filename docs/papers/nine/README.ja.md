# 滑らかな平面三次曲線に沿う9回のブローアップ

[English](README.md) · [ANNS v1.2 第V章 §6.3、752頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=770) · [Chen–Filip–Sun–Tosatti–Zhang 系1.2](https://arxiv.org/pdf/2609.26716v1#page=2)

[**`ANNSExamples.Nine.nine_point_semipositive`**](NinePoint.lean#L273-L280) は、反標準束上に滑らかなエルミート計量を構成します。曲率は曲面全体で半正値になり、最後の狭義変換の近傍で零になります。

入力は零でない斉次三次式 `f`、滑らかさ `f.Simple`（各標準アフィン座標で零点における微分が非零）、および [`Along f A Z 9`](NinePoint.lean#L45-L50) です。射影平面から始め、各段階でその時点の曲線上の任意の点と、そこを中心とする ANNS のブローアップ座標を取ります。次の曲線は[中心以外の部分の逆像の閉包](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPStrictClosure.lean#L27-L28)です。無限近点も許します。[`exists_along`](NinePoint.lean#L253-L269) で任意の長さの列が存在することも確認できます。

## 証明の流れ

講義ノートが引用した系を、[小池・髙倉の論文](https://arxiv.org/abs/2612.34962) の[公開 Lean 補足資料](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/tree/385ebde59ad3ff9e07451fd3d161b7154105a7a5)を用いる別証明で導きます。対象は ANNS の点ブローアップで表した滑らかな三次曲線の場合です。5名の原論文の証明や一般の分類定理は対象に含みません。

1. [初期段階](NinePoint.lean#L121-L162)の三次曲線は種数1の反標準因子で、その因子束を曲線に制限した次数は9です。
2. [各段階](NinePoint.lean#L73-L104)で [`KT3.CI.DP.Realizes.first`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPRealizedCut.lean#L46-L66) と [`KT3.CI.DP.Blow.anticanonical`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPCanonicalFano.lean#L37-L41) を使います。制限束は1点を引いたものになります。[Kähler 性の保存](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPKahler.lean#L88-L95)と[正則1形式の降下](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPDescent.lean#L67)から $H^1(X,\mathcal O_X)$ の消滅も保たれます。補足資料が要求する[比較同型](NinePoint.lean#L166-L176)には二つの零空間の間の唯一の線形同型を使います。
3. 9回目で次数は零です。最後の曲面と狭義変換に [`KT3.CI.DP.Flag.metric_of_flag`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPApplication.lean#L49-L74) を適用します。制限束が捩れの場合も非捩れの場合も含みます。[del Pezzo 多様体を扱う系](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/Corollary13Curve.lean#L43-L56)で必要な8回目の曲面の反標準束の豊富性は仮定しません。

## 検証方法

ANNS 本体から独立した用例です。Linux または WSL に Git、Python 3.10 以降と Elan を用意し、補足資料の[固定された依存先](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lake-manifest.json)を使います。`NinePoint.lean` のあるディレクトリで次の手順を実行します。

```sh
example="$PWD/NinePoint.lean"
git clone https://github.com/takayuki-koike-math/ueda-global-complete-intersections.git paper
cd paper
git checkout --detach 385ebde59ad3ff9e07451fd3d161b7154105a7a5
python3 verify.py --check
export LEAN_NUM_THREADS=4
lake exe cache get
lake build PaperImports @anns/+ANNS.ChapterIII.PlaneCurveAffine @anns/+ANNS.ChapterIII.FubiniStudyMetric
LEAN_NUM_THREADS=1 lake env python3 verify.py -j 2 --output .build/lean
lake env sh -c 'LEAN_PATH="$PWD/.build/lean:$LEAN_PATH" lean -DautoImplicit=false -DwarningAsError=true "$1"' sh "$example"
```

同じコミットの検証に成功した `.build/lean` が既にあれば、そのまま使い、`verify.py --output` の行は省略できます。追加で指定した ANNS モジュールは、補足資料の `PaperImports` だけでは揃わない用例の依存先です。

## 互換性の確認

Lean `4.37.0-rc1` で警告をエラーとして検査しました。7件の公理検査の依存先は `propext`、`Classical.choice`、`Quot.sound` のみです。用例の59宣言をカーネルで再検査しました。補足資料が固定する環境と、この用例を収めた版の ANNS・Oka を用いる環境の双方で合格しました。

さらに、用例が直接・間接に読み込む補足資料の1,099モジュールを確認しました。この版の ANNS を使い、1,098本の証明項を Lean カーネルで再検査し、[`NormalJacobian`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/NormalJacobian.lean) 1本を固定コミットの公開ソースから再コンパイルしました。

この版の ANNS で用例を再検査するには、同じシェルで論文のコンパイル済みモジュールを使います。別の場所にこの版の ANNS を用意し、`lake build ANNS Oka` が成功したディレクトリの絶対パスを `anns` に指定してください。論文の補助ライブラリ2本は固定版を保ちます。

```sh
anns=/absolute/path/to/anns-lean
lake env sh -c '
  aux="$PWD/.lake/packages/UedaTypeLinearization/LeanProjects"
  libs="$aux/UedaTypeLinearization/.lake/build/lib/lean:$aux/SiegelMajorant/.lake/build/lib/lean"
  export LEAN_PATH="$PWD/.build/lean:$libs:$1/.lake/build/lib/lean:$LEAN_PATH"
  lean -DautoImplicit=false -DwarningAsError=true "$2"
' sh "$anns" "$example"
```

このコマンドは、指定した依存先を読み込んで用例を検査します。補足資料の証明項の再検査は含みません。論文側のビルドや依存先の設定は変更しません。
