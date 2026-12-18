# III.2.58　被約複素空間上のベクトル束

ANNS v1.2 pp.432–433。入口は `import ANNS.ChapterIII.BundlesOnSpaces`。
主な名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle`。
[利用例](../Examples/BundlesOnSpaces.lean) と [依存検査](../Verification/BundlesOnSpacesAudit.lean) を併記した。

## 同型類

`proposition_2_58 h hr r` は被約複素空間 X で E を O_X(E) に送る写像の全単射性を与える。階数 r は任意の自然数。`classification` は両方向に使える同値である。
`classification_symm` は局所自由層から実際の束を作る逆写像を II.3.103 の枠で計算する。
`lines` は直線束と Pic の同一視、`lineCech_apply` は II.3.104 の被覆と単元値の Čech 類までの一致を表す。

## 定義と比較

- `Object` は複素ベクトル空間の族、全空間の位相、線形な局所自明化、構造層上の可逆遷移行列を持つ。`ofAtlas` では点での表示からコサイクル条件を証明し、`unique` で行列の一意性を示す。被約性は切断がすべての点での値で決まることに使う。
- `Object.Isomorphic` は共通細分の上で可逆正則行列により表される、底空間上の同相写像の存在をいう。I.7 の貼り合わせから `Object.isomorphic_iff`、II.3.103 の層の降下から `Object.iso_sections` を得る。
- `Object.sections` は II.3.103 の貼り合わせによる元の環付き空間上の加群層。`Object.Holomorphic` は各局所自明化での係数が構造層の切断であることを表す。`Object.values` は任意の開集合でこの二つの切断を対応させる。`values_res`、`evaluate_add`、`evaluate_smul`、`continuous_values` が制限、加法、スカラー倍、全空間への連続性を与える。

## 非被約の場合

`nonreduced` は III.2.31(ii) の二重点における 1+ε を 1 行 1 列の行列として扱う。これは 1−ε を逆元に持ち、全点で単位行列と同じ値をとるが、行列として異なる。ここで示したのは遷移データの情報が失われることであり、異なる直線束の同型類の存在までは主張しない。構造層上の行列を用いる II.3.103 の降下は非被約でも適用できる。
