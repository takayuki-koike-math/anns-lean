# III.2.123　局所自由層のユニタリ平坦構造

ANNS v1.2 p.474。入口は `import ANNS.ChapterIII.UnitaryFlatBundles`。
[利用例](../Examples/UnitaryFlatBundles.lean) と [依存・公理の検査](../Verification/UnitaryFlatBundlesAudit.lean)。

## 非被約空間で何を調べるか

`ComplexGeometry.AnalyticGeometry.SpaceBundle.Flat` の `Structure X M r` は正の階数、局所枠とそのユニタリ遷移条件を持つ。構造の存在は `definition_2_123 X M r`。各重なりの各点の近くで、遷移行列の成分が構造層の定数切断に等しいことを `OnOverlap` で要求する。

* `reduced_iff` は被約複素空間で点値行列が局所定数かつ各点でユニタリという判定を与える。
* `double_point` は二重点上の一次の冪零元を使う。全点で値が 1 の可逆行列でもこの条件を満たさない例になる。
* `line_iff` は階数 1 の局所的な単位円値の表示。 `Structure.dual` は双対の枠を構成し、`conjugate` は逆転置が成分ごとの複素共役になることを示す。

## 正則束の表示で使う

`ComplexGeometry.HolBundle.Presentation.flat_bundle_iff` が III.2.58 の正則束表示に移す。Hausdorff かつ第二可算の複素多様体で、正階数と、適合する正則枠を選んだ束の層に同型であることとが合わせて同値になる。

`u : P.IsUnitaryFlat` の枠を正規直交とする滑らかな計量は `u.metric`。選んだ枠で `u.gamma_zero`、任意の座標表示で `u.theta_zero`、混合次数の形式で `u.d_square` が使える。定義の後の補足のうち零曲率の直線束から局所枠を作る逆向きはこの項目では扱っていない。
