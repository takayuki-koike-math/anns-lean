# III.2.71–72　主化の貼り合わせと特異集合の解消

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。特異集合がコンパクトな場合の有限解消には `Marked.Samuel.compact_singular_resolution` を使えます。

ANNS v1.2, pp.441–442。一般の存在を用いる箇所と、点ごとの計算だけで処理できる箇所を分けています。

```lean
import ANNS.ChapterIII.LocalResolutionDescent
import ANNS.ChapterIII.SamuelCompactResolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check PointPrincipal.isolated_reduced_2_71
#check PointPrincipal.discrete_2_71
#check PrincipalizationInput.withGluing
#check Marked.Samuel.compact_singular_resolution
#check IdentityGluing.Separated.isolated_towers
#check IdentityGluing.Separated.isolated_2_72
```

## III.2.71 と式 (168)

* `PointPrincipal.resolve_one` は一点に台をもつイデアルについて、極大イデアルの冪の簡約という茎の条件から一段のブローアップを構成します。`PointPrincipal.resolve` では最低次数の斉次項に関する条件を使えます。式 (168) は元のイデアルの全変換を保ち、重複度を含みます。
* `PointPrincipal.resolve_along` はコンパクト集合 K 上で台が孤立し、各点で上の簡約があるとき、K を含む開集合と K に入る台の点の数に等しい段数の解消を返します。`isolated_reduced_2_71` はさらに各点の茎が根基イデアルの場合を処理し、式 (168) と SNC 条件を満たす因子の存在と一意性を返します。この仮定は一般の III.2.71 に加えていません。
* `LocalConstruction.enlarge` は台全体を含む近傍上の有限列を恒等射で延長します。`PrincipalizationInput.withGluing` は、台がコンパクトなら非コンパクトな母空間でも局所主化から大域的な主化を得ます。全域で有限段の主化を任意の台に要求することはありません。

## III.2.72

`IdentityGluing` は開部分とその外で定義された恒等射を、構造層を含めて貼り合わせます。特異集合全体を含む近傍上の局所有限塔からの延長を `resolve_singular_from_local` で使います。`PrincipalizationInput.remark_2_72_compact` は旧入力を要求するため、特異集合がコンパクトでもこの含意は使えません。

`IdentityGluing.Separated` では互いに離れた有限個の部分に対する列を段数の和の列に統合します。`isolated_2_72` はコンパクトな特異集合の各点を一つずつ取り出す開近傍とその上での解消を受け取り、固有改変、正則部分での同型、特異集合の逆像の SNC、有限列を返します。`isolated_towers` は各点を解消する局所有限塔から使えます。特異点の局所解消そのものはこれらの仮定です。

## 任意の開部分への制限

`IdentityGluing.OpenRestriction.log_on_square` は開埋め込みへの制限で対数解消を保存します。段数は増えず、開部分で既約成分が分かれても SNC が成立します。`IdentityGluing.OpenRestriction.Levels.uniform_bound` は、一つの塔について、例外集合との交わりがある固定したコンパクト集合に収まるすべての開部分に共通の有限段数の上界を返します。

## 孤立点と有限列

* `IdentityGluing.Separated.local_log_iff` は、K と交わる台が孤立点からなるとき、K の近傍で対数解消が存在することを各点の近傍での存在に帰着します。
* `IdentityGluing.Prefix.tower_iff_finite` は被約複素空間の特異集合が有限なとき、大域的にやがて同型となる解消塔が存在することと各点の近傍上で解消塔が存在することが同値であると示します。最初に与える各近傍はほかの特異点も含んで構いません。`finite_tower_2_72` は正則部分での同型、SNC、相対コンパクト開集合ごとの局所有限性をまとめて得る入口です。

* `PointPrincipal.initial_2_71` は、K と台の共通部分の各点での初項に関する条件 `InitialAt` または極大イデアルの冪の簡約から式 (168) を得ます。台の孤立性は仮定しません。`initial_steps` は有限性と、該当する点の個数以下という段数の上界も含みます。

## 主化と解消の仮定・検査

主化の入力には [`Marked.principalization_input`](../ANNS/ChapterIII/MarkedPrincipalizationInput.lean) を渡せます。解消の場合は[有限解消の条件と旧版からの移行](RESOLUTION.ja.md)を確認してください。

[用例](../Examples/LocalResolutionDescent.lean) と [依存検査](../Verification/LocalResolutionDescentAudit.lean) を収録しています。茎の計算からの一点・孤立点の主化と、点ごとの解消からの大域化では、一般の主化、貼り合わせ付き主化、一般の解消塔の存在を使っていないことも検査します。

## 取り込んだ Oka 追加ファイル

原ファイルの内容を保って収録しました。値は各分冊の SHA256SUMS の SHA-256 です。

| 分冊 | 配布識別子 | SHA-256 |
|---|---|---|
| 205 | `open-pair` | `93738c90ffd0817a6b6966da15ba495b3f5892aba50532b092f46103a9b9a667` |
| 206 | `extend-modification` | `ec024d87eedb20e544e0519de12d965cb892538094fa40692998186fab265466` |
| 207 | `extend-center` | `08ec2ab8a336f623c02ccbcd3b0966d7bef86bb4bcefa217b7ad441767c79305` |
| 208 | `point-step` | `24b843bca1012ddfa61ef3159c7fd472c01d285ab4e825f6fecfbdfd960201c2` |
| 209 | `identity-resolution` | `5e6b9747ed64219d1a0bf508a784358f6e9ae0bfe74bfae311793e8f3728b939` |
| 210 | `local-tower` | `e113f4fd91b140571300418c126ac80af5fccd5c3a17bb46e21af30d4608e39e` |
| 211 | `relative-tower` | `4fe445053f98d48f38d5cf6bb94b6749e71924c0669ab3fa65211a2bec697b46` |
| 212 | `point-principal` | `ef796945cf6e1b99c965b592c496256b0a85d224980f2e4f78f7cc16e85dc793` |
| 213 | `discrete-resolution` | `53dc4db2eda9c32e24088b918108abbfbcd58352e7c46bfe8b6a4def6543c2d7` |
| 214 | `separate-steps` | `c52c5cebde0fa97722ba85fe5204a01d1816902e0c7ea1250c4d8fff2ee8252a` |
| 215 | `separate-finite` | `07aaa7194c6202aef19fc7941fec7f499fa8c31743a0a2d4e12b97759230b787` |
| 216 | `resolution-open` | `d2c26f9ea023aaa7483059891b7318eb9de00a38504d54d3d83fca03a41e2248` |
| 217 | `resolution-tower` | `359155408ad27b86c86fe92e2257c56be534fec0740b7e7b70610974af484383` |
| 218 | `separate-germ` | `4106e75551dd925251cc45a1a2d1cf179f23a3ffd17614d6f7da649bbf48c05e` |
| 219 | `resolution-prefix` | `6fe368e658bcb786266f52b4f7c11ce42dd236eb52173a61b7e0d101cf249cbe` |
| 220 | `initial-resolution` | `06d589ee97c7e72faefcbdfc7971d780255aa35b42bbc596180134c58bf68e85` |


曲面で極大イデアルの冪の簡約がなくても主化を行うには [曲面での降下法](SURFACE_RESOLUTION.ja.md) の `surface_168` を使えます。一般の主化の存在は使いません。


局所次元 1 以下の被約複素空間では、[正規化写像を点ブローアップの塔に分解する定理](CURVE_RESOLUTION_TOWER.ja.md) を使えます。無限個の特異点があっても一般の解消の存在を仮定しません。
