# III.2.100　局所ポテンシャルによる引き戻し

`import ANNS.ChapterIII.PullbackByPotentials` で使える。
ANNS v1.2 pp.455–456 に従って、正閉 (1,1) カレントの正則写像による引き戻し、部分多様体への制限、特異解析集合との積を扱う。

## 多様体上で使う

`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential` を開く。
`Data B` は点を中心とする開近傍ごとの多重劣調和ポテンシャル、各近傍での有限値点の稠密性、重なりでの多重調和関数による差のデータである。
`global_eq_iff` は `Global B` での等式を、すべての重なりでの係数カレントの等式と同値にする。
`Data.glued` は実際のテスト関数の零拡張による制限を使う。
`change_current` は座標変換を III.1 の `Bidegree.pullCurrent` で書き、式 (124) の変数変換と (125) の微分との可換性に帰着する。

`remark_2_100 hF P` は正則写像 F に対し引き戻しの存在と一意性を `Admissible F P` と同値にする。
各局所表示の逆像の連結成分ごとに合成が恒等的に −∞ でないという条件である。
`admissible_iff` でポテンシャルの選び方によらないこと、`centers_iff` で各点に対応する一つの表示で調べられることが分かる。
`compose_chart` で局所計算に移り、`restriction` で部分多様体に適用できる。`identity` と `Pull.comp` が恒等写像と合成の規則である。

## 座標上の証明

`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent` の `current Ω u` は
u の実数値代表が定める正則分布に i∂∂̄ を作用させた外積代数値カレントである。
`Potential.positive` は型、d 閉性、半正値性、実性を与え、複素次元 0 でも成り立つ。
`current_eq` は二つの表示の同値性を `Shift` に帰着する。
分布的複素 Hessian が消える差の両符号に III.2.82 を適用し、代表元の和の一意性から極がないことを示し、III.2.84 を適用する。
差の等式は元の二つのポテンシャルの極でも成立する。
`independent` は正則写像と合成した後の局所可積分性と等式を同時に運ぶ。

ここでは本文に従って局所ポテンシャルの表示を与える。任意の正閉 (1,1) カレントからこの表示を得るのは III.2.118 の課題である。


## 特異解析集合への制限

以下の `Source` と `Restriction` は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration` の下にある。

* III.2.96 の積分カレントを `ht : IsIntegral h a C K A p T₀` として固定する。p ≥ 1 とする。
  `T₀` は I.8 のコンパクト台付きテスト形式上の連続線形汎関数である。
  `Source.IntegrableAlong` は正則部分で誘導体積に関してほとんど至る所で有限かつ絶対可積分という条件を使う。
  解消の座標のコンパクト集合をまず選び、その後で例外集合を除く。底のコンパクト集合の逆像は固有性からコンパクトなので、特異点をまたぐ積分も有限個の座標で検査できる。
* `Bidegree.Frame.J_gram` で接写像 M に対する体積係数を det(MᴴM) と同定し、`Frame.bound` で任意の係数をその定数倍で押さえる。Cauchy–Binet の展開は `Frame.cauchy_binet` にある。
  `Source.resolution_independent` は二つの解消の正則部での実 Jacobian による変数変換と例外集合の零測度性を使う。
  `Source.integrableAlong_iff` は局所ポテンシャルと周囲の座標を同時に替えても条件が同じことを示す。
* `Source.integrableAlong_iff_components` は多重劣調和関数に対する使いやすい判定である。解消の各座標で、合成が定義域の各連結成分で恒等的に −∞ にならないことと同値である。正則部上の茎の全射性から座標関数を持ち上げ、局所左逆の存在、Gram 行列式の正値性、有限値点の稠密性をこの順に導く。

### 積を計算する

`Source.singular_2_100` は、各点の近傍で重み付き積分カレントと i∂∂̄(uTₐ) を一意に構成する。座標上のテスト形式に対する値は `Source.family_integral`、`Restriction.Family.weighted_action`、`Family.wedge_apply` を使う。
`Source.IntegrableAlong.L1_convergence` は任意の減少平滑近似列について、正則部での誘導体積に関する局所 L¹ 収束を示す。
`Source.IsWedge.smooth_limit` は i∂∂̄uⱼ と Tₐ の積の弱収束を示す。
`Source.IsWedge.positive` は型 (n−p+1,n−p+1)、実性、d 閉性と半正値性を与える。変数に依存する行ベクトルを使って試験するときにも非負測度を得る。

`Source.restriction_2_100` は `AdmissibleAlong` の下で、各点を含む座標領域上の正閉カレントの族を与える。
`Source.global_compatibility` と `WedgePatch.compatible` は、別の表示から構成した族との一致をすべての共通部分で、テストの零拡張と III.1 の双正則な引き戻しを使って表す。
`Source.regular_2_100` は正則点の近傍で通常の引き戻しを積分したものに一致することを示す。
複素 p 次元で現れる 2^p は i dz ∧ d z̄ が実面積の 2 倍であるためで、`Restriction.ProperParam.sample_top` と `paired_lebesgue` で正規化を検査している。

### 連結性だけでは足りない例

`Restriction.Axes.crossing_2_100` で既出の被約空間 `Node.J` の台 {zw=0} の連結性と log |z|² の極を確認できる。
`Axes.no_mass` は z=0 の枝の点を内点にもつコンパクト集合に対し、誘導体積でほとんど至る所有限という条件が破れることを示す。

### 仮定と出典

二つの解消を与えたときの比較には、解消の存在定理は不要です。特異解析集合への制限では、[`Source.AdmissibleAlong`](../ANNS/ChapterIII/GlobalSingularWedge.lean) が局所ポテンシャルの可積分性に加えて滑らかな固有モデルの存在を要求します。v0.68.0 の `IsIntegral` の定義にはこの存在条件は含まれません。[追加仮定の一覧](ASSUMPTIONS.md#singular-restriction-model)も参照してください。
一般の積分カレントの存在については III.2.96 の項に戻る。本文が局所有界な場合に挙げる [De3, §2.A, Proposition (2.1)] は上の証明の外部入力に加えていない。
