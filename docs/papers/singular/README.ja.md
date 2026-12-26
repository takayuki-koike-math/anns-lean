# 被約曲線の無限型から正則な定義関数へ

[English](README.md) · [論文の定理を使う例](ReducedDefiningFunction.lean) · [ANNS の無限型から出発する例](ReducedInfiniteType.lean) · [検証記録](verification.log)

[ANNS v1.2 定理 IV.8.15](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=711)（本文 693 頁、PDF 711 頁）のうち、**被約因子の正則な定義関数を得る部分**に対応する外部用例です。講義の曲線はただ一つの通常尖点を持つ有理曲線です。この部分は、小池 [*Ueda-type linearization for singular curves*](https://arxiv.org/abs/2612.09133) の [定理 1.1](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/UedaSupplement/Theorems.lean#L23-L39) を使うと、有理性や特異点の種類を指定せずに得られます。局所楕円ファイブレーションの結論は対象外です。

Hausdorff な複素曲面の中のコンパクト連結被約解析曲線 $C$ で、法束が正則に自明な場合を扱います。無限型の仮定から、ある近傍から単位円板への固有全射正則写像 $F$ が得られます。法束の位数が $1$ なので、[零因子はちょうど $C$](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/Main/WeightedPowerMap.lean#L111-L135) です。実際に零点集合が $C$ に一致し、各 $p\in C$ で $(F_p)=I_{C,p}$ が成り立ちます。

## 二つの入力

いずれも名前空間は `SingularCurveExample` です。

- [`definingFunction`](ReducedDefiningFunction.lean#L24-L46) は [`Ueda.Manuscript.InfiniteTypeOfNormal`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ManuscriptTheoremsAssembly.lean#L20-L29) を入力します。法束のあるユニタリ平坦延長 $L$ について、$\mathcal{O}_X(C)\otimes L^{-1}$ が $C$ に沿う[形式完備化で自明](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/Formal/ManuscriptFormalCondition.lean#L47-L57)という条件です。
- [`definingFunctionOfOrders`](ReducedInfiniteType.lean#L217-L226) は [`ANNS.ChapterIV.SmoothCurve.InfiniteType C`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/ANNSUeda/Order.lean#L91-L99) を入力します。任意の正の位数の定義関数系が存在すれば十分で、次数ごとに別の系を選べます。名前空間に `SmoothCurve` とありますが、曲線の滑らかさは仮定しません。

[`fixedSystem_iff`](ReducedInfiniteType.lean#L121-L134) は、位数 1 の系 $A$ を固定したとき、一次部分と遷移係数を保って任意の位数を達成できることと、論文の無限型が同値であることを示します。[IV.8.3 の被約曲線版](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/ANNSUedaBridge/JetLiftReduced.lean#L30-L57) を使い、余法層の枠の双対を取ると遷移係数が逆になる点を照合します。[`ofOrders`](ReducedInfiniteType.lean#L205-L214) は各次数で選んだ系を一次部分が一致するように取り直し、論文の無限型を導きます。

## 実行方法

2本を同じディレクトリに置き、`D` にその絶対パスを指定します。論文の補足資料が固定する [Lean 4.37.0-rc1](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/lean-toolchain)、[ANNS v0.87.0 と mathlib](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/lake-manifest.json#L1-L30) を使います。実行場所は論文のプロジェクトです。

```sh
git clone https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves.git
cd ueda-type-linearization-for-singular-curves
git checkout --detach 9e29e4172b6a2d298f1c430183e5362017d9cbe5
lake build UedaSupplement @anns/+ANNSUeda.NormalComparison @anns/+ANNSUedaBridge.JetLiftReduced
D=/absolute/path/to/docs/papers/singular
T=$(mktemp -d)
lake env lean -DwarningAsError=true -R "$D" -o "$T/ReducedDefiningFunction.olean" "$D/ReducedDefiningFunction.lean"
LEAN_PATH="$T:$(lake env printenv LEAN_PATH)" lean -DwarningAsError=true -R "$D" "$D/ReducedInfiniteType.lean"
```

検証時は依存パッケージ全10件の版を照合し、ビルド済みの依存先を再利用しました。論文側の入口2本と用例2本を警告をエラーとしてコンパイルし、カーネルで4モジュール20定数を再検査しました。用例の4宣言は `propext`、`Classical.choice`、`Quot.sound` にのみ依存します。[論文側の型と公理の検査](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/Verification/Audit.lean) 8件にも合格しました。
