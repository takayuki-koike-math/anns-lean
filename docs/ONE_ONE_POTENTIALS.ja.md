# III.2.118　(1,1) 次の ∂∂̄ 補題

ANNS v1.2 pp.470–471。入口は `import ANNS.ChapterIII.OneOnePotentials`。
[用例](../Examples/OneOnePotentials.lean) と [依存検査](../Verification/OneOnePotentialsAudit.lean)。

## 大域版

`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms` の
`Smooth` と `Distribution` に同名の API がある。`Sections A U p q` は自明直線束の形式、
または分布係数のカレント。`Exact` はすべての局所表示で一つの大域 1 形式の全微分と
一致すること。`exact_iff` は (2,0), (1,1), (0,2) 成分の分解である。

- `Vanishes A` は構造層の H¹ の消滅を II.3.66 の群で表したもの。
- `lemma_2_118_general`、`lemma_2_118_general_real`、`exact_iff_hessian_general` は
  連結成分間で次元が異なる場合も含む。III.2.114 で得た局所解を正則切断による
  商で貼り、零次の核を正則性で同定し、層の長完全列から大域解を得る。
  この貼り合わせは `FirstVanishing.glue` として任意のアーベル群の層に再利用できる。
- 純次元の Hausdorff σ コンパクト多様体では `lemma_2_118`、`lemma_2_118_real` が
  本文の III.2.116 を通る証明。実数値版は共役と虚部で i∂∂̄u の符号まで確認する。

## 局所版

`local_real` は実閉の (1,1) 形式またはカレントに対する近傍での存在を与える。
カレントの Poincaré 補題の必要部分は III.2.114 の局所解 u に対し ∂u が正則なことを示し、
III.2.22 の滑らかなホモトピーで補正して導いた。
`Distribution.local_psh` と `psh_display` では各座標での強正テストによる半正値性から、
局所可積分な多重劣調和関数 u と、制限したカレントがその i∂∂̄ に等しいという等式を得る。

`ANNS.ChapterIII.LocalDolbeault.Regularization.lemma_2_118_psh` が座標版。
[De4, I (5.8)] の当該部分を、実分布の畳み込み、二重の正則化による半径の比較、
単調極限の局所可積分性および III.2.82 の弱判定から証明。テスト関数の族と
分布の作用の交換は `pettis` と `integral_interchange` で正当化した。
`difference_smooth` は二つのポテンシャルの差を滑らかな実多重調和関数として与える。
−∞ での引き算を避け、共通領域の各点で u = v + f と主張する。

この補題に新たな外部入力はない。III.2.103 の大域的な汎関数との照合は
[局所ポテンシャルの構成](SIU_POTENTIAL_COMPARISON.ja.md) を参照。
