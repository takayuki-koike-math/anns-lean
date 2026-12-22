# III.2.136　小平の埋め込み定理

`import ANNS.ChapterIII.KodairaEmbedding` の名前空間 `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding` に [利用例](../Examples/KodairaEmbedding.lean) の三つの結論があります。原文は ANNS v1.2 pp.483–485 です。

## 主張の読み方

* `theorem_2_136` はコンパクト Hausdorff 複素多様体上で、L に正の計量があることと、ある m₀ 以上の全ての m で Lᵐ が `VeryAmple` であることの同値です。`kodaira_forward` から直接 m₀ を取り出せます。
* `Global L` は大域正則切断空間です。`hzero` が II.3.61 の H⁰ と複素線形に同一視し、`finite_global` が III.2.121(i) により有限次元性を与えます。`VeryAmple` は有限次元性と、任意の基底について `Realizes` を満たす射影写像の存在です。`VeryAmple.exists_basis` が基底と写像を同時に取り出します。大域切断空間の次元が零でも射影空間を空集合として扱い、空な多様体も含めました。
* `Realizes` は任意の局所枠での斉次座標表示 `BySections`、正則埋め込み、双対トートロジカル束の引き戻しと与えた直線束との正則同型からなります。`evaluation_kernel` が原文の超平面モデルと照合し、`independent_of_basis` が基底の選択を消去します。
* 逆向きには一つの正の冪で十分です。`embedding_iff` はその同値、`kodaira_converse` は任意の切断系が共通零点を持たず、定める写像が正則はめ込みなら正の計量が存在するという形です。

## 証明と依存関係

[式 (191)](KODAIRA_UNIFORM_INTERPOLATION.ja.md) の二点補間で単射性、一次の芽の補間で微分の単射性を示します。`tangentJet` は座標直線に沿って局所環から双対数環への準同型を作り、`first_square` は極大イデアルの二乗がその核に入ることを証明します。微分がある方向で消えると、切断の比もその方向で微分が消えます。`prescribe_direction` で各座標の一次項を指定すると、その方向は零です。

`Defines.pullbackIso` は評価の核の一致から各ファイバーの同型を作り、局所枠で正則性を証明します。逆向きでは Mini-Exercise III.2.26 の商計量をはめ込みと束同型を通して移します。`root_weight` は局所重みを m で割ったものが L 上の計量を定めることを確認します。

ここで用いる III.2.135 は単調近似版で、近似は証明中で具体的に与えます。III.2.121(i) の有限次元性を通じて Oka 側の Cartan の定理を利用します。特異点解消・主イデアル化・特異空間上の円板の外部入力はいずれも使いません。
