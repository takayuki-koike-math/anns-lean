# 局所正則性・トーラス・de Rham複体 — v0.37.0

この文書は **v0.37.0 時点の履歴**です。v0.38.0で一般多様体の形式・ホモトピー・カレント双対性を進めました。[現在の範囲と残作業](I8_NATIVE_DUALITY_PROGRESS.md)を参照してください。以下の残作業の記述は当時のものです。

今回、**I.8.37・I.8.38・I.8.44・I.8.45・I.8.48・I.8.59**を記載した表現の範囲で完成扱いにしました。mini-exerciseはI.8.38、I.8.48、I.8.59の3問です。数学的な外部入力は追加していません。**Chapter I §8全体はまだ完成していません。** 一般の楕円型作用素、一般多様体上の双対性・de Rham同型、後半のHodge理論などが残っています。

番号ごとの宣言、本文・Appendixのページ、未完了部分は[定理索引](THEOREM_INDEX.md)と[機械可読の対応表](coverage.json)を参照してください。この文書はv0.37.0の増分を説明します。

## 新しく完成した項目

| ANNS | 証明した内容 | 主な入口 |
| --- | --- | --- |
| I.8.37、本文pp.152–156 | 局所L²弱∂̄の右辺が滑らかなとき、元の関数とa.e.一致する一つのC∞代表元を開集合全体で構成 | [LocalDbarSmoothRegularity](../ANNS/ChapterI/LocalDbarSmoothRegularity.lean) |
| I.8.38(i)–(iii)、Appendix pp.849–851 | 任意のa.e.周期的局所L²データの商トーラスへの降下、実際の正則化畳み込みと弱微分の同時収束、商多様体・平坦計量・積分での係数4のエネルギー公式 | [ComplexTorusSectionEnergy](../ANNS/ChapterI/ComplexTorusSectionEnergy.lean)、[PeriodicLocalData](../ANNS/ChapterI/PeriodicLocalData.lean) |
| I.8.44、本文p.161 | 単連結な底空間上の平坦Cousin cocycleを実際に自明化。貼り合わせた全空間と積の同相、局所定数のフレーム、滑らかさと各ファイバーの基底まで構成 | [FlatSimplyConnectedFrame](../ANNS/ChapterI/FlatSimplyConnectedFrame.lean) |
| I.8.45、本文pp.161–162 | 星型開集合上の全次数のPoincaré補題。実際の動径積分で原始形式を作り、外微分と商コホモロジーの消滅を証明 | [PoincareStarDomain](../ANNS/ChapterI/PoincareStarDomain.lean)、[RadialFormHomotopy](../ANNS/ChapterI/RadialFormHomotopy.lean) |
| I.8.48(i)–(iii)、Appendix pp.851–852 | 穿孔平面の閉1形式が完全となることと円周周期が0であることの同値。角度形式の類を実際のH¹の1元基底として構成 | [PuncturedAngularBasis](../ANNS/ChapterI/PuncturedAngularBasis.lean) |
| I.8.59、本文p.178、Appendix p.853 | 全てのEuclidean次元で、標準自明複素直線束の関数に対するHodge Laplacianが座標2階微分の和の負号となることを証明 | [EuclideanScalarHodgeLaplacian](../ANNS/ChapterI/EuclideanScalarHodgeLaplacian.lean) |

I.8.44は既存のI.7.26–30のCousin cocycleによる束モデルを使用します。I.8.45は開集合上の実際の滑らかな交代形式とその商を使用します。I.8.48の複素平面は実2次元の表現で、角度形式の座標式との一致も証明済みです。単に次元1の抽象空間を用意して「コホモロジー」と呼ぶ形式化ではありません。

## 局所解析から幾何学的トーラスへ

[L1FourierRepresentation](../ANNS/ChapterI/L1FourierRepresentation.lean)は逆Fourier積分と分布をFubiniで比較します。[SobolevSmoothRepresentatives](../ANNS/ChapterI/SobolevSmoothRepresentatives.lean)は全整数Sobolev次数から一つの滑らかな代表元を構成します。弱積則、実際のcutoff、Fourier/Bessel評価を使って各局所化の次数を上げ、[SmoothAEGluing](../ANNS/ChapterI/SmoothAEGluing.lean)で代表元を貼り合わせます。

局所接続方程式 `dbar_j f + Gamma_j f = h_j` も、局所的に滑らかな行列係数・右辺から全Sobolev次数と滑らかな代表元を導きます。変換後の接続行列を構成し、実際の非自明束の局所座標へ適用しています。[BundleLocalSmoothRegularity](../ANNS/ChapterI/BundleLocalSmoothRegularity.lean)はその入口です。任意の楕円型主シンボルや、大域的な弱接続の座標独立な実現まで証明したという意味ではありません。

トーラスについては商のチャート、滑らかな関数との同一視、商写像の微分による接ベクトル、平坦Riemannian計量、局所Gram行列式と積分を構成しました。小さな向き付きチャートのEuclidean体積とHaar測度を照合し、既存の有限分割による積分と等しいことを証明しています。弱データの降下、正則化の収束、nativeな自明束切断のエネルギー公式が同じ関数・同じ測度について接続されています。

I.8.40には、任意の有限次元実内積空間上の弱Poisson方程式の局所L²版を追加しました。[LocalLaplacianRegularity](../ANNS/ChapterI/LocalLaplacianRegularity.lean)は滑らかな右辺から滑らかな代表元を作ります。**一般の楕円型作用素・任意の分布解に対する原文の定理全体は未完了**です。

## ホモトピー、台付きコホモロジー、立方体

[EuclideanFormHomotopy](../ANNS/ChapterI/EuclideanFormHomotopy.lean)はCartanの公式、パラメータ積分、実際のpullbackからホモトピー公式を導きます。I.8.42は開集合・自明な完全複素係数の全次数で対応し、次数0も基本定理で扱っています。I.8.43では有限次元開集合の位相的な可縮性から、端点固定Whitney近似を使って滑らかな収縮を作ります。滑らかな収縮自体を追加の仮定にしていません。

[CompactCylinderIsomorphism](../ANNS/ChapterI/CompactCylinderIsomorphism.lean)は、実際のLF試験形式と外微分を使って

`H_c^(p+1)((0,1) × U,F) ≃ H_c^p(U,F)`

を全ての非負次数で構成します。逆写像は積分1の具体的なbump関数を使うThom写像です。補正ホモトピーの微分恒等式とコンパクト台を証明し、商での両側逆を導いています。円柱上の台付き閉0形式は0になることも証明しました。

[StandardCubeCohomology](../ANNS/ChapterI/StandardCubeCohomology.lean)は標準座標の開立方体 `{x : Fin n → R | all 0 < x_i < 1}` の実際の台付きコホモロジーを、最高次数で係数空間、他の次数で0と計算します。次元0を含みます。繰り返しThom形式による生成元と積分の値も構成しています。任意の滑らかなambient同相とその滑らかな逆は、開集合の実際の台付き商に線形同型を誘導します。

I.8.46–47の一般のnative多様体・非自明平坦束、および向き付き多様体の積分との完全な照合は残っています。開集合での計算を、そのまま一般多様体版の完成と数えてはいません。

I.8.46の通常コホモロジー側も、[OrdinaryCylinderCohomology](../ANNS/ChapterI/OrdinaryCylinderCohomology.lean)で全次数を証明しました。射影と中央断面の実際のpullbackが互いに逆になります。アフィンな変形を時間円柱全体の開近傍で構成し、先のホモトピー公式を適用しています。pullbackの合成則も実際のFréchet微分の連鎖律から証明しました。これにより開集合・自明係数の場合には、通常コホモロジーと台付きコホモロジーの両方の円柱同型が揃っています。

## 穿孔平面とMayer–Vietoris

I.8.48(iii)では、閉1形式を `Complex.exp` で複素平面へ引き戻して動径原始関数を作ります。デッキ変換による差が実際の円周積分に等しいことを示し、周期0なら局所対数を介して原始関数を穿孔平面へ降ろします。主値対数の分岐切断をまたぐ滑らかさも局所対数で証明しています。これにより

`[eta] = (period(eta) / (2*pi)) • [omega]`

が実際の商で成り立ちます。Appendixの周期による基底の説明を参照し、原始関数の構成には証明済みの動径ホモトピーと指数被覆を用いた別証明を採用しました。

I.8.48の後、本文pp.165–166の番号のない台付きMayer–Vietoris列も進めました。[CompactFormMayerVietoris](../ANNS/ChapterI/CompactFormMayerVietoris.lean)は有限次元実ノルム空間の2開集合に対して、零拡張による対角写像・差写像の短完全性を証明します。全射性にはmathlibの滑らかな1の分割を実際に構成して用います。これを外微分付き複体にし、mathlibのホモロジー長完全列を適用しています。[具体的な商上のAPI](../ANNS/ChapterI/CompactMayerVietorisQuotients.lean)は各位置の値域と核の一致を与えます。

通常の形式についても、[OpenFormMayerVietoris](../ANNS/ChapterI/OpenFormMayerVietoris.lean)で短完全性を証明しました。実際の制限は外微分と可換で、重なりで一致する形式は滑らかに貼り合わせられます。全射性には開集合の和の上でmathlibの滑らかな1の分割を構成し、相対的な台の条件から重み付き形式の延長の滑らかさを証明します。コンパクト台や、空でない開集合という追加の仮定は置いていません。

[OpenMayerVietorisQuotients](../ANNS/ChapterI/OpenMayerVietorisQuotients.lean)は、通常の閉形式を完全形式で割った実際の商で長完全列を与えます。各位置で値域と核の一致を証明し、通常・台付きとも先頭の次数0での単射性を `diagonal_zero_injective` として公開しています。`OpenDeRham.Cohomology U p` は次数 `p` を表します。既存の `ZeroCohomology` との同型と、次数 `p+1` を表す既存の `PositiveCohomology U p` との同型も明示しました。通常・台付きの両方の列が同じ開集合・同じ外微分について使える状態です。

索引ではこの準備をI.8.49に関連づけていますが、**Poincaré双対性I.8.49そのものは未証明**です。一般多様体・非自明平坦束への移行と、通常・台付きの接続写像を積分ペアリングと比較することが残ります。

## Hodge演算子と残る範囲

I.8.59では行列式・余因子から1形式のHodge starを構成し、原文の左wedgeの符号規約でHermitian積との関係を証明しました。最高次数のstar、実際の外微分、余微分、Laplacianを接続しています。[EuclideanHodgeFormalAdjoint](../ANNS/ChapterI/EuclideanHodgeFormalAdjoint.lean)は実際の積分による形式随伴の恒等式も証明します。これはEuclidean計量・自明直線束・関数の場合であり、一般計量・全次数・一般束のI.8.60以降を完成扱いにはしていません。

依存関係上の主な残作業は次の通りです。

- I.8.1–13の未完成部分：内在的な部分多様体構造、一般の接続・管状近傍・Ehresmann・Morse・一般標的へのWhitney近似。
- I.8.22：一般束からの接続の構成、任意の境界付き多様体へのStokesの幾何学的実現。
- I.8.29–36・40：任意の変数主シンボル、一般束、局所逆評価、Rellichの局所化、大域的随伴定義域・Fredholm・Green作用素。
- I.8.41–54：整数の滑らかな鎖と連続特異鎖の比較、一般多様体の形式複体への移行、積分との整合、Poincaré双対性・カレント・de Rham同型。
- I.8.56以降：一般のHodge理論、Gaffney、Aronszajn、Greene–Wuと後続例。既存のHilbert作用素の補題を、幾何学的作用素の実際の定義域へ接続する必要があります。

三角形分割の存在はユーザー承認済みですが、一般多様体への入力としてはまだ適用していません。Lee D.5は以前に証明へ置き換え済みです。未完成の一般楕円型定理などを新たな仮定に置き換えて、完成数を増やすことはしていません。[入力台帳](external-inputs.json)に適用済み入力・未適用の承認・出典を区別して記録しています。

## 利用例と検証

- [局所弱∂̄の滑らかな代表元](../Examples/SmoothLocalDbarRepresentative.lean)
- [Poincaré補題と平坦束のフレーム](../Examples/PoincareAndFlatFrames.lean)
- [Hodge演算子・円柱・立方体](../Examples/HodgeAndCompactCohomology.lean)
- [周期・標準立方体・Mayer–Vietoris](../Examples/PeriodsAndMayerVietoris.lean)

警告をエラーとして扱う全体ビルド、索引の宣言照合、全利用例、公理依存監査と、配布ZIPの独立展開による再検証を[検証記録](VERIFICATION.md)にまとめています。カーネル監査の許可公理はLean/mathlibの標準基礎公理3種のみです。
