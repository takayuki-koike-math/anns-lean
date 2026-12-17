# 正則ベクトル束と局所自由層

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 pp.403–404、定義 III.2.11 と命題 III.2.12 に対応します。
[利用例](../Examples/HolomorphicBundles.lean) は階数 0、任意の局所枠、層の射とファイバーの対応を含みます。
名前空間は `ANNS.ChapterIII.ComplexGeometry.HolBundle` です。

## 定義と式 (142)

- `Presentation A V r` はファイバーの族、全空間の位相と複素構造、開被覆をなす線形な局所自明化の組です。自明化は mathlib の `Trivialization` を使い、前向きと逆向きの正則性を各々の定義域で要求します。基底に Hausdorff 性、第 2 可算性があれば `P.manifold` が全空間にも両性質を与えます。
- `definition_2_11` は I.7 の束アトラスで、遷移行列の各成分が正則であることと、すべての自明化を双正則にする全空間の複素構造が存在することを同値にします。複素構造の一意性は恒等写像の双正則性で述べます。基底の各点で次元が異なっても使えます。
- `formula_142` と `transitions_iff` は正則な行列作用と II.3.103 の行列条件を結びます。`P.toAtlas` は層の枠から作った行列を使います。`P.transition_apply` でその値が実際に「j で復元して i で読む」線形写像であることを確認しています。
- `P.fiberBundle` と `P.vectorBundle` は元の全空間に対する mathlib の構造です。ファイバーには部分空間位相を入れます。純次元の基底に `P.analyticBundle`、実スカラー制限に `P.smoothBundle` が使えます。後者では各ファイバーに整合する実スカラー作用を明示します。

## 正則切断と任意の局所枠

`P.sectionsEquiv U` は層の切断を、開部分多様体 U から全空間への正則な切断と同一視します。`P.localFrame i` は標準基底を戻した枠です。任意の正則枠 e に対し、`e.from_good` と `e.to_good` が座標行列と逆行列の正則性を与えます。`e.trivialization` が実際の線形自明化、`e.charts` がその双正則性です。`e.unique` は任意の部分開集合での切断の展開の存在と一意性をまとめています。

## 命題 III.2.12

`theorem_2_12 A r` の写像は束の同型類に正則切断の層の同型類を対応させます。`classification A r` は同じ全単射を両向きに使える同値として提供します。

1. `P.homEquiv Q` は II.3.108 の局所枠による復元を使い、層の射を各ファイバーで線形な正則写像に戻します。階数条件は置きません。
2. `P.inverse Q` は各点で可逆なら逆写像も正則であることを局所行列で示します。`P.isoEquiv Q` が束同型と層同型を同一視します。
3. `Gluing.ofModule` は II.3.103 の遷移行列から I.7.35 の構成で束を作ります。`Gluing.sectionIso` は II.3.103 の `GeometricDescent.comparison` を適用した層の同型です。枠ごとの式は `Gluing.recover_read` で追えます。

## 式 (143) と階数が変わる場合

`P.formula_143 x` の左辺は茎を極大イデアル倍で割った空間です。`P.formula_143_germ` は剰余類を代表切断の値に送る式、`P.vanish_iff` は評価の核、`P.formula_143_map` と `P.formula_143_linear` は射に関する自然性です。

`Varying.classify` は II.3.103 の `OpenRank.varyingEquiv` と上の全単射を合成します。局所定数な階数関数と、各値の逆像上の束の同型類を一組として扱います。`Varying.component` から連結成分ごとの階数の一定性が従い、空の階数領域や全体で階数が有界でない場合も扱えます。`Varying.varyingHom` は二つの階数関数の共通の各領域に制限して射を復元します。

[検査](../Verification/HolomorphicBundlesAudit.lean) は上の同値が依存する第II章の具体的な宣言までたどります。ここで用いた層の射には、III.2.13 で区別される第I章流の局所定階数条件は付いていません。
