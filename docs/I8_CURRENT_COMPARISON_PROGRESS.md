# I.8：一般多様体・非自明平坦係数への拡張 — v0.42.0

> Historical v0.42.0 record. The general integration and ordinary singular comparison are now proved in the precise scope of [v0.43.0](I8_GENERAL_DE_RHAM_PROGRESS.md). The remaining claims below describe that earlier release.

今回は95モジュール・677明示宣言・利用例9件を追加しました。I.8.53の大域的積分写像、I.8.54の一般多様体上のČech比較と通常の特異コホモロジー比較を進めています。ANNS v1.2の印刷頁171–174、I.7.24、Appendix A.1（777–779頁）と、既存のI.8.52の証明を参照しました。

**I.8全体、I.8.53全体、I.8.54全体はいずれも未完了です。** I.8の番号付き68項目は証明済み31、部分対応28、未着手9です。今回、数学的外部入力は追加していません。

## I.8.53：今回証明したこと

積分側では、有限次元・Hausdorff・σコンパクトな滑らかな実多様体、向きに適合したチャート被覆、有限階数の複素平坦束を明示します。向きはANNS I.8.53と同じ幾何学的仮定です。補助的なコンパクトexhaustionへの独立性は証明済みです。「一般多様体」は、全域チャートや全域平行フレームを要求しないという意味で使っています。

一般多様体の任意の開集合上で、元の接空間と束のファイバーを使う局所形式を定義しました。滑らかさは開集合内部で課し、境界を越える滑らかな延長は要求していません。双対の試験形式には、その開集合に含まれる全コンパクト台のFréchet空間から作る実際のLF位相を与えました。

通常形式、コンパクト台付き双対形式、LF双対カレントのMayer–Vietoris列を構成しました。多様体上の滑らかな1の分割と実際の零延長・制限写像から完全性を証明し、mathlibの接続準同型を適用しています。コンパクト台付き列と通常形式の列では0次の端点の単射も含みます。完全性や分割の存在を入力にはしていません。

局所形式の積分は、テストのコンパクト台の近傍で一致する大域形式を実際に構成して定義します。この補助延長とexhaustionへの独立性、線形性、制限写像との整合性を証明しました。大域的な平行フレームは仮定しません。外微分との符号付き可換性から、全相補次数p+q=nで実際のコホモロジー商への写像を構成し、既存の符号付き整数幾何学次数にも移しています。p=0とq=0の両端を同じ構成で扱います。大域的な代表元は従来の分割で定義した内在的積分に一致します。

通常形式とカレントの実際の接続準同型の代表元について、同じ持ち上げを積分する公式と符号(−1)^(p+1)を証明しました。さらに、チャート内の双対テスト形式をユークリッド空間へ移す連続線形同型を構成しています。チャート境界での滑らかな零延長、固定台ごとの両方向の連続性、LF連続性、接続微分との可換性をすべて証明しました。

固定した次元nに対してANNSの符号を含むカレント複体を構成し、その実際のMayer–Vietoris短完全列・接続写像・長完全列も証明しました。次数を整数へ移すと、既存の幾何学的カレント複体そのものに一致します。通常形式の同じ持ち上げを積分することで、符号付き接続写像の代表元が一致することを、全隣接相補次数で証明しました。余分なスカラー符号は残らず、テスト次数0への端点も含みます。

さらに、mathlibの実際のホモロジー類と既存の核・像による商の代表元が一致することを証明しました。一般の複体形状、非負次数の通常形式、連続双対、符号付きnativeカレントを含みます。この対応により、積分と接続写像の可換性を、全隣接相補次数で線形写像そのものの等式として証明しています。同じ可換図式はmathlibのホモロジーと実際の商コホモロジーの両方にあります。二つの開集合に対応する積複体も、実際の射影・包含から積コホモロジーと同一視し、通常形式と符号付きカレントの完全性を商空間上の「像＝核」として証明しました。

元の多様体積分が実際のチャートの外積積分に一致することを示し、滑らかな形式から積分カレントへの単射性を、一般多様体の任意の開集合と大域で証明しました。これは形式の単射性であり、コホモロジー写像の一般大域的な全単射性とは区別しています。

さらに0次では、実際のコホモロジー上の積分写像の単射性も、一般多様体の任意の開集合と大域で証明しました。次元を超えた交代形式が0になることから、最高テスト次数のカレント境界が0であることを用います。非自明平坦係数と符号付き幾何学次数の両方を含み、良被覆は不要です。

適合チャートの座標像が標準立方体である局所開集合では、通常・カレントコホモロジーを計算し、実際の内在的積分による比較が全相補次数で同型になることを証明しました。周囲の束は非自明でよく、多様体全体の単連結性や全域チャートは不要です。

残るのは、一般多様体でこのコホモロジー写像が全単射になる大域的な議論です。制限・差写像の図式と新しい積コホモロジー表示を照合し、適切な被覆・細分による帰納へ進める必要があります。I.8.49のPoincaré双対性・有限次元性、コンパクト台付きカレントとの比較、double/exhaustionも区別して残しています。ANNS I.8.55が注意するように、被覆の可縮な交差を自動的にチャート立方体とは見なしていません。

## I.8.54：Čech比較と通常の特異コホモロジー

任意の多様体開被覆に対して、実際のnative形式のČech–de Rham二重複体を構成しました。形式の貼り合わせと多様体上の1の分割から行の完全性を証明しています。適合チャートに従属し、非空な有限交差が可縮な被覆では、既存の平滑化とホモトピー積分から列の原始を得ます。

Appendix A.1の全次数の比較をこの実際の二重複体へ適用し、通常のnative de Rhamコホモロジーと平行切断のČechコホモロジーを同一視しました。非自明平坦係数、無限被覆、0次を含みます。被覆細分に関する自然性、細分写像の選択独立性、代表元が実際の全複体の境界になる判定も証明しています。Appendix A.1.5の次数1のマイナス符号と次数2のd(b+f)=n−Fもnative平坦係数で得ています。

通常の連続特異コホモロジーは、mathlibの整数係数の特異鎖複体の双対として扱います。複素係数のスカラー作用を実際の余鎖から商へ降ろしました。可縮なチャートではmathlibのホモトピー不変性と証明済みの普遍係数定理から全次数の局所比較を得ています。

**0次では、任意の滑らかな有限次元多様体で、通常のde Rhamコホモロジーと通常の連続特異コホモロジーの複素線形同型を証明しました。** 局所定数関数とmathlibのH_0の弧状連結成分による計算を使います。空の多様体と非連結多様体も含み、良被覆や三角形分割の入力は不要です。

滑らかな収縮を時間円柱の近傍で与えた一般多様体については、全次数の通常スカラー特異コホモロジー比較も証明しました。収縮データを実際の連続ホモトピーへ移して位相的可縮性を導き、正次数では既存の具体的原始と通常特異コホモロジーの消滅を使います。0次は既存の値による正規化を保ち、比較写像は収縮と基点の選択に依存しません。全域チャートは不要です。これはスカラー係数・実際の滑らかな収縮を与えた場合の定理です。

任意の多様体に対する高次の通常特異コホモロジーとの大域比較は残ります。特にI.7.24の通常特異/Čech比較、小さい特異鎖・細分・切除との接続が必要です。一般多様体の良被覆の存在も、この版では仮定として導入していません。検証済みの明示的有限対角線全複体と、別に構成したmathlibの圏論的全複体との同一視も別項目です。

## 利用入口

| 用途 | 主な公開API・モジュール |
| --- | --- |
| 一般大域積分の実際の代表元 | [NativeIntegrationGlobalRepresentatives](../ANNS/ChapterI/NativeIntegrationGlobalRepresentatives.lean) — globalCohomologyMap_classOf, globalIntegrationCycles_val |
| 全相補次数の商への積分写像 | [NativeIntegrationCohomology](../ANNS/ChapterI/NativeIntegrationCohomology.lean) — cohomologyMap, geometricCohomologyMap |
| 制限・exhaustion独立性 | [NativeIntegrationNaturality](../ANNS/ChapterI/NativeIntegrationNaturality.lean) |
| 一般非自明束の接続代表元 | [NativeFlatRegularConnecting](../ANNS/ChapterI/NativeFlatRegularConnecting.lean) |
| 固定次元・符号付き接続の積分代表元 | [NativeSignedIntegrationConnecting](../ANNS/ChapterI/NativeSignedIntegrationConnecting.lean) — connecting_signed_integration, exists_compatible_signed_representatives |
| 実際のホモロジー・商上の接続可換図式 | [NativeIntegrationConnectingDiagram](../ANNS/ChapterI/NativeIntegrationConnectingDiagram.lean) — homologyIntegration_connecting, cohomologyMap_connecting |
| 代表元を保つ同一視 | [NativeOpenHomologyRepresentatives](../ANNS/ChapterI/NativeOpenHomologyRepresentatives.lean), [NativeSignedHomologyRepresentatives](../ANNS/ChapterI/NativeSignedHomologyRepresentatives.lean) |
| 商空間上の実際の完全列 | [NativeFlatMayerVietorisQuotients](../ANNS/ChapterI/NativeFlatMayerVietorisQuotients.lean), [NativeSignedMayerVietorisQuotients](../ANNS/ChapterI/NativeSignedMayerVietorisQuotients.lean) |
| 符号付き完全列と既存整数複体の同一視 | [NativeOpenSignedCurrentComparison](../ANNS/ChapterI/NativeOpenSignedCurrentComparison.lean) — complex_eq_signed, geometricComplex_eq |
| コンパクト台付きMayer–Vietoris | [NativeOpenCompactSequence](../ANNS/ChapterI/NativeOpenCompactSequence.lean) |
| 本来のLF位相でのチャート同型 | [NativeOpenChartContinuity](../ANNS/ChapterI/NativeOpenChartContinuity.lean) — testContinuousEquiv |
| 内在積分と座標積分・一般単射性 | [NativeOpenChartIntegral](../ANNS/ChapterI/NativeOpenChartIntegral.lean) — openCurrent_chart, openCurrent_injective, regularLM_injective |
| 一般多様体での0次コホモロジー単射性 | [NativeIntegrationDegreeZero](../ANNS/ChapterI/NativeIntegrationDegreeZero.lean) — cohomologyMap_zero_injective, globalCohomologyMap_zero_injective |
| 局所立方体での実際の積分同型 | [NativeOpenCubeIntegration](../ANNS/ChapterI/NativeOpenCubeIntegration.lean) — cubeIntegrationEquiv |
| native良被覆・全次数比較 | [NativeCechAllDegrees](../ANNS/ChapterI/NativeCechAllDegrees.lean) — deRhamCechEquiv, globalDeRhamCechEquiv |
| 細分自然性・選択独立性 | [NativeCechFlatNaturality](../ANNS/ChapterI/NativeCechFlatNaturality.lean) |
| Appendixの具体的代表元 | [NativeCechZigzag](../ANNS/ChapterI/NativeCechZigzag.lean) |
| 任意の多様体の通常特異H^0 | [ManifoldSingularDegreeZero](../ANNS/ChapterI/ManifoldSingularDegreeZero.lean) — singularAllComponentsEquiv |
| 滑らかな収縮を与えた一般多様体の全次数比較 | [ManifoldContractibleSingularComparison](../ANNS/ChapterI/ManifoldContractibleSingularComparison.lean) — contractionSingularEquiv, contractionSingularEquiv_independent |
| 局所の通常特異比較 | [NativeChartSingularComplex](../ANNS/ChapterI/NativeChartSingularComplex.lean) — chartSingularComplexEquiv |

実際の使用例は[大域積分](../Examples/NativeGlobalIntegration.lean)、[局所積分比較と一般の0次単射性](../Examples/NativeLocalCubeIntegration.lean)、[一般多様体の特異比較](../Examples/ManifoldSingularComparison.lean)、[native良被覆](../Examples/NativeCechComparison.lean)、[細分](../Examples/NativeCechNaturality.lean)を参照してください。定理番号は[索引](THEOREM_INDEX.md)または`python3 scripts/lookup.py I.8.53`で検索できます。

[符号付き接続の利用例](../Examples/NativeSignedConnecting.lean)では、実際の積分代表元と既存の整数次数の複体の一致も確認しています。

[商コホモロジーの利用例](../Examples/NativeCohomologyDiagram.lean)では、可換図式と完全性を組み合わせ、積分した接続類の制限が消えることと、局所類の差では表せないことを検出する使い方を示しています。

## 演習・外部入力・保存

Appendix A.1の一般比較とA.1.5の低次数の符号を、一般多様体・非自明係数へ拡張しました。今回、mini-exerciseや章末問題の全体を新たに完成扱いにはしていません。121件の演習のAppendix解答位置と195件の参考文献台帳は保持しています。

適用中の数学的外部入力は**0件**です。滑らかな三角形分割の存在は承認済みですが未導入です。Lee D.5の証明とChapter IIの既存成果は保持しました。I.8.22の境界、I.8.29–36等の一般楕円型系、I.8.49の大域双対性などは引き続き部分対応です。

全体ビルドを警告エラー扱いで実行し、8792明示宣言・89利用例・24292宣言の公理依存を検証しました。許容基礎公理はpropext、Classical.choice、Quot.soundだけです。配布ZIPは独立に展開し、プロジェクトのコンパイル済みファイルなしで同じ検証を実行します。[検証記録](VERIFICATION.md)に対象ハッシュを保存します。

以前のLeanコード・利用例1159ファイル、検証記録181ファイル、固定台帳7ファイル、v0.41.0 ZIP、Round84原本と994ファイルを保持しました。生成されるCatalogCheckは更新しています。GitHub公開・push・リモートCI・WSL再起動は実行していません。
